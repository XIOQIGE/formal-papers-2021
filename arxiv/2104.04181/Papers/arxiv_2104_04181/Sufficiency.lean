module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Karl H.
   Johansson, Branka Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of
   Multiple Systems over Multiple Markov Fading Channels", arXiv:2104.04181 (v1),
   https://arxiv.org/abs/2104.04181. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04181.MarkovMarginals

/-!
# Persistent Serial Scheduling Policy and Sufficiency of Theorem 1

Constructs the deterministic stationary persistent serial scheduling policy
(`\ref{sec:suf_policy}`, Fig. `\ref{fig:scheduling}`) from a finite-block channel-selection
sequence $\mathbf{v}_1,\dots,\mathbf{v}_L$, establishes geometric tail bounds on no-reset streaks
and AoI distributions across multi-sensor round-robin turns, and proves the sufficiency direction
of Theorem 1 (`\ref{theo:main}`): $\rho_{\max}^2 \lambda_\infty < 1$ implies
`IsStabilizable ch proc`.

## Main declarations

- `Papers.«arxiv-2104.04181».minAoI`, `Papers.«arxiv-2104.04181».argMinLast`,
  `Papers.«arxiv-2104.04181».scheduledSensor`, `Papers.«arxiv-2104.04181».turnPhase`: AoI-based
  recovery of the active sensor and intra-turn phase.
- `Papers.«arxiv-2104.04181».persistentSerialPolicy`: deterministic stationary persistent serial
  round-robin policy (`\ref{sec:suf_policy}`).
- `Papers.«arxiv-2104.04181».turnsLeft`: remaining sensor turns before a target sensor is
  scheduled.
- `Papers.«arxiv-2104.04181».theorem_1_sufficiency`: sufficiency of
  $\rho_{\max}^2 \lambda_\infty < 1$ for `IsStabilizable ch proc` (`\ref{theo:main}`).

## Source correspondence

- `\label{sec:suf_policy}`, `\label{eq:policy_long}`, `\label{eq:policy_short}`,
  `\label{eq:suf_rho}`: `minAoI`, `argMinLast`, `scheduledSensor`, `turnPhase`,
  `persistentSerialPolicy`, `turnsLeft`.
- `\label{theo:main}` (sufficiency): `theorem_1_sufficiency`.

## Formalization notes

None in this module (see `README.md#formalization-notes` for paper-level errata).
-/

@[expose] public section

namespace Papers.arxiv_2104_04181

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

section PersistentSerialPolicy

/-- Minimum Age-of-Information across all `N` sensors. -/
def minAoI {N : ℕ} [NeZero N] (φ : Fin N → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty φ

lemma minAoI_def {N : ℕ} [NeZero N] (φ : Fin N → ℕ) :
    minAoI φ = Finset.univ.inf' Finset.univ_nonempty φ := rfl

lemma minAoI_le {N : ℕ} [NeZero N] (φ : Fin N → ℕ) (i : Fin N) :
    minAoI φ ≤ φ i :=
  Finset.inf'_le φ (Finset.mem_univ i)

lemma exists_eq_minAoI {N : ℕ} [NeZero N] (φ : Fin N → ℕ) :
    ∃ i : Fin N, φ i = minAoI φ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty φ
  exact ⟨i, hi.symm⟩

lemma minAoI_filter_nonempty {N : ℕ} [NeZero N] (φ : Fin N → ℕ) :
    (Finset.univ.filter fun i ↦ φ i = minAoI φ).Nonempty := by
  obtain ⟨i, hi⟩ := exists_eq_minAoI φ
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Canonical minimum-AoI sensor index (smallest index attaining `minAoI φ`), identifying the
most recently reset sensor in a round-robin cycle even under ties. -/
def argMinLast {N : ℕ} [NeZero N] (φ : Fin N → ℕ) : Fin N :=
  (Finset.univ.filter fun i ↦ φ i = minAoI φ).min' (minAoI_filter_nonempty φ)

lemma argMinLast_def {N : ℕ} [NeZero N] (φ : Fin N → ℕ) :
    argMinLast φ =
      (Finset.univ.filter fun i ↦ φ i = minAoI φ).min' (minAoI_filter_nonempty φ) := rfl

lemma argMinLast_spec {N : ℕ} [NeZero N] (φ : Fin N → ℕ) :
    φ (argMinLast φ) = minAoI φ :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (minAoI_filter_nonempty φ))).2

lemma argMinLast_le_of_eq_minAoI {N : ℕ} [NeZero N] {φ : Fin N → ℕ} {i : Fin N}
    (hi : φ i = minAoI φ) : argMinLast φ ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

lemma minAoI_add_one {N : ℕ} [NeZero N] (φ : Fin N → ℕ) :
    minAoI (fun i ↦ φ i + 1) = minAoI φ + 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := exists_eq_minAoI φ
    calc minAoI (fun j ↦ φ j + 1) ≤ φ i + 1 := minAoI_le (fun j ↦ φ j + 1) i
      _ = minAoI φ + 1 := by rw [hi]
  · conv_rhs => rw [minAoI_def]
    rw [Finset.le_inf'_iff]
    intro i _
    exact Nat.add_le_add_right (minAoI_le φ i) 1

/-- Incrementing every AoI by `1` preserves `argMinLast` identically, even when ties occur. -/
theorem argMinLast_add_one {N : ℕ} [NeZero N] (φ : Fin N → ℕ) :
    argMinLast (fun i ↦ φ i + 1) = argMinLast φ := by
  have hfilter : (Finset.univ.filter fun i ↦ φ i + 1 = minAoI (fun j ↦ φ j + 1)) =
      Finset.univ.filter fun i ↦ φ i = minAoI φ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, minAoI_add_one]
    omega
  refine le_antisymm ?_ ?_
  · apply argMinLast_le_of_eq_minAoI
    rw [minAoI_add_one, argMinLast_spec φ]
  · apply argMinLast_le_of_eq_minAoI
    have hmem : argMinLast (fun j ↦ φ j + 1) ∈
        Finset.univ.filter fun i ↦ φ i + 1 = minAoI (fun j ↦ φ j + 1) :=
      Finset.min'_mem _ (minAoI_filter_nonempty _)
    rw [hfilter, Finset.mem_filter] at hmem
    exact hmem.2

/-- When all sensors satisfy `1 ≤ φ i` and sensor `k` resets to `1` while all others increment
by `1`, `argMinLast` updates to `k`. -/
theorem argMinLast_update_reset {N : ℕ} [NeZero N] {φ : Fin N → ℕ}
    (hpos : ∀ i, 1 ≤ φ i) (k : Fin N) :
    argMinLast (fun i ↦ if i = k then 1 else φ i + 1) = k := by
  let φ' : Fin N → ℕ := fun i ↦ if i = k then 1 else φ i + 1
  have hmin : minAoI φ' = 1 := by
    refine le_antisymm ?_ ?_
    · calc minAoI φ' ≤ φ' k := minAoI_le φ' k
        _ = 1 := by simp [φ']
    · rw [minAoI_def, Finset.le_inf'_iff]
      intro i _
      by_cases hik : i = k
      · simp [φ', hik]
      · have hpi := hpos i
        simp only [φ', hik, ↓reduceIte]
        omega
  have hk_eq : φ' k = minAoI φ' := by simp [φ', hmin]
  refine le_antisymm (argMinLast_le_of_eq_minAoI hk_eq) ?_
  have hspec := argMinLast_spec φ'
  rw [hmin] at hspec
  by_contra hne
  have hne' : argMinLast φ' ≠ k := fun h ↦ hne (le_of_eq h.symm)
  have hpi := hpos (argMinLast φ')
  change (if argMinLast φ' = k then 1 else φ (argMinLast φ') + 1) = 1 at hspec
  simp [hne'] at hspec
  omega

/-- Sensor scheduled at state `φ` under persistent serial round-robin scheduling:
the cyclic successor `(argMinLast φ + 1) mod N`. -/
def scheduledSensor {N : ℕ} [NeZero N] (φ : Fin N → ℕ) : Fin N :=
  ⟨((argMinLast φ).1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

lemma scheduledSensor_def {N : ℕ} [NeZero N] (φ : Fin N → ℕ) :
    scheduledSensor φ = ⟨((argMinLast φ).1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := rfl

lemma scheduledSensor_add_one {N : ℕ} [NeZero N] (φ : Fin N → ℕ) :
    scheduledSensor (fun i ↦ φ i + 1) = scheduledSensor φ := by
  simp only [scheduledSensor_def, argMinLast_add_one]

lemma scheduledSensor_update_reset {N : ℕ} [NeZero N] {φ : Fin N → ℕ}
    (hpos : ∀ i, 1 ≤ φ i) (k : Fin N) :
    scheduledSensor (fun i ↦ if i = k then 1 else φ i + 1) =
      ⟨(k.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
  simp only [scheduledSensor_def, argMinLast_update_reset hpos k]

/-- Periodic channel-selection phase `(φ (argMinLast φ) - 1) mod L` tracking the number of
consecutive failed attempts in the current sensor's turn (`\ref{eq:suf_rho}`). -/
def turnPhase {N : ℕ} [NeZero N] (L : ℕ) [NeZero L] (φ : Fin N → ℕ) : Fin L :=
  ⟨(φ (argMinLast φ) - 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩

lemma turnPhase_def {N : ℕ} [NeZero N] (L : ℕ) [NeZero L] (φ : Fin N → ℕ) :
    turnPhase L φ = ⟨(φ (argMinLast φ) - 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := rfl

lemma turnPhase_add_one {N : ℕ} [NeZero N] (L : ℕ) [NeZero L] {φ : Fin N → ℕ}
    (hpos : ∀ i, 1 ≤ φ i) :
    turnPhase L (fun i ↦ φ i + 1) =
      ⟨((turnPhase L φ).1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
  apply Fin.ext
  simp only [turnPhase_def, argMinLast_add_one, Nat.add_sub_cancel]
  have h1 : 1 ≤ φ (argMinLast φ) := hpos (argMinLast φ)
  have hsub : φ (argMinLast φ) = (φ (argMinLast φ) - 1) + 1 := by omega
  conv_lhs => rw [hsub]
  simp [Nat.add_mod]

lemma turnPhase_update_reset {N : ℕ} [NeZero N] (L : ℕ) [NeZero L] {φ : Fin N → ℕ}
    (hpos : ∀ i, 1 ≤ φ i) (k : Fin N) :
    turnPhase L (fun i ↦ if i = k then 1 else φ i + 1) =
      ⟨0, NeZero.pos L⟩ := by
  apply Fin.ext
  simp only [turnPhase_def, argMinLast_update_reset hpos k, ↓reduceIte, Nat.sub_self,
    Nat.zero_mod]

/-- Persistent serial round-robin scheduling policy (`\ref{sec:suf_policy}`, `\ref{eq:policy_long}`,
`\ref{eq:policy_short}`): persistently schedules `scheduledSensor φ` using the periodic channel
selection rule `vSeq (turnPhase L φ)` until a packet succeeds, then advances to the next sensor. -/
def persistentSerialPolicy {S : Type*} {N M : ℕ} [NeZero N] (L : ℕ) [NeZero L]
    (vSeq : Fin L → (S → Fin M)) : Policy N M S :=
  fun φ s ↦ AdmissibleAction.single N M (scheduledSensor φ) (vSeq (turnPhase L φ) s)

lemma persistentSerialPolicy_def {S : Type*} {N M : ℕ} [NeZero N] (L : ℕ) [NeZero L]
    (vSeq : Fin L → (S → Fin M)) (φ : Fin N → ℕ) (s : S) :
    persistentSerialPolicy L vSeq φ s =
      AdmissibleAction.single N M (scheduledSensor φ) (vSeq (turnPhase L φ) s) := rfl

lemma persistentSerialPolicy_assign_scheduled {S : Type*} {N M : ℕ} [NeZero N] (L : ℕ) [NeZero L]
    (vSeq : Fin L → (S → Fin M)) (φ : Fin N → ℕ) (s : S) :
    (persistentSerialPolicy L vSeq φ s).assign (scheduledSensor φ) =
      some (vSeq (turnPhase L φ) s) := by
  simp [persistentSerialPolicy_def]

lemma persistentSerialPolicy_assign_ne {S : Type*} {N M : ℕ} [NeZero N] (L : ℕ) [NeZero L]
    (vSeq : Fin L → (S → Fin M)) (φ : Fin N → ℕ) (s : S) {n : Fin N}
    (hn : n ≠ scheduledSensor φ) :
    (persistentSerialPolicy L vSeq φ s).assign n = none := by
  simp [persistentSerialPolicy_def, hn]

/-- Number of sensor-reset turns remaining before sensor `n₀` is scheduled. -/
def turnsLeft {N : ℕ} [NeZero N] (φ : Fin N → ℕ) (n₀ : Fin N) : ℕ :=
  (n₀.1 + N - (scheduledSensor φ).1) % N

lemma turnsLeft_def {N : ℕ} [NeZero N] (φ : Fin N → ℕ) (n₀ : Fin N) :
    turnsLeft φ n₀ = (n₀.1 + N - (scheduledSensor φ).1) % N := rfl

lemma turnsLeft_lt {N : ℕ} [NeZero N] (φ : Fin N → ℕ) (n₀ : Fin N) :
    turnsLeft φ n₀ < N :=
  Nat.mod_lt _ (NeZero.pos N)

lemma turnsLeft_add_one {N : ℕ} [NeZero N] (φ : Fin N → ℕ) (n₀ : Fin N) :
    turnsLeft (fun i ↦ φ i + 1) n₀ = turnsLeft φ n₀ := by
  simp only [turnsLeft_def, scheduledSensor_add_one]

/-- `turnsLeft φ n₀ = 0` holds if and only if sensor `n₀` is currently scheduled. -/
theorem turnsLeft_eq_zero_iff {N : ℕ} [NeZero N] (φ : Fin N → ℕ) (n₀ : Fin N) :
    turnsLeft φ n₀ = 0 ↔ scheduledSensor φ = n₀ := by
  have hN : 0 < N := NeZero.pos N
  have hn₀ : n₀.1 < N := n₀.2
  have hs : (scheduledSensor φ).1 < N := (scheduledSensor φ).2
  rw [turnsLeft_def, Fin.ext_iff]
  constructor
  · intro h0
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
    have hlt : n₀.1 + N - (scheduledSensor φ).1 < 2 * N := by omega
    have hq_lt : q < 2 := by
      by_contra hge
      have h2 : 2 ≤ q := not_lt.mp hge
      have : 2 * N ≤ N * q := by nlinarith
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq_lt with hq0 | hq1
    · have : q = 0 := by omega
      subst this
      omega
    · have : q = 1 := by omega
      subst this
      omega
  · intro heq
    rw [heq]
    have hsub : n₀.1 + N - n₀.1 = N := by omega
    rw [hsub, Nat.mod_self]

/-- When `scheduledSensor φ ≠ n₀`, advancing `scheduledSensor φ` by `1` modulo `N` decrements
`turnsLeft φ n₀` by `1`. -/
theorem turnsLeft_succ_mod {N : ℕ} [NeZero N] {φ φ' : Fin N → ℕ} (n₀ : Fin N)
    (hne : scheduledSensor φ ≠ n₀)
    (hstep : scheduledSensor φ' = ⟨((scheduledSensor φ).1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩) :
    turnsLeft φ' n₀ + 1 = turnsLeft φ n₀ := by
  have hN : 0 < N := NeZero.pos N
  have hn₀ : n₀.1 < N := n₀.2
  have hs : (scheduledSensor φ).1 < N := (scheduledSensor φ).2
  have hs_ne : (scheduledSensor φ).1 ≠ n₀.1 := fun h ↦ hne (Fin.ext h)
  rw [turnsLeft_def, turnsLeft_def, hstep]
  dsimp only
  by_cases hs1 : (scheduledSensor φ).1 + 1 < N
  · rw [Nat.mod_eq_of_lt hs1]
    by_cases hlt : (scheduledSensor φ).1 < n₀.1
    · have h1 : (n₀.1 + N - ((scheduledSensor φ).1 + 1)) % N =
          n₀.1 - (scheduledSensor φ).1 - 1 := by
        have heq : n₀.1 + N - ((scheduledSensor φ).1 + 1) =
            (n₀.1 - (scheduledSensor φ).1 - 1) + N := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (n₀.1 + N - (scheduledSensor φ).1) % N = n₀.1 - (scheduledSensor φ).1 := by
        have heq : n₀.1 + N - (scheduledSensor φ).1 = (n₀.1 - (scheduledSensor φ).1) + N := by
          omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hgt : n₀.1 < (scheduledSensor φ).1 := by omega
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · have hs_eq : (scheduledSensor φ).1 = N - 1 := by omega
    have hmod0 : ((scheduledSensor φ).1 + 1) % N = 0 := by
      have : (scheduledSensor φ).1 + 1 = N := by omega
      rw [this, Nat.mod_self]
    rw [hmod0]
    have h1 : (n₀.1 + N - 0) % N = n₀.1 := by
      simp only [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hn₀]
    have h2 : (n₀.1 + N - (scheduledSensor φ).1) % N = n₀.1 + 1 := by
      have heq : n₀.1 + N - (scheduledSensor φ).1 = n₀.1 + 1 := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
    omega

end PersistentSerialPolicy

section WordProductGeometricDecay

/-- Row sum of the `j`-step error matrix product starting at phase `r` and channel state `s`
along the periodic sequence `vSeq : Fin L → (S → Fin M)`. -/
def noResetRowSum {S : Type*} [Fintype S] [DecidableEq S] {M L : ℕ} [NeZero L]
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M))
    (j : ℕ) (r : Fin L) (s : S) : ℝ :=
  ∑ s' : S,
    wordProduct ch (fun t : Fin j ↦ vSeq ⟨(r.1 + t.1) % L, Nat.mod_lt _ (NeZero.pos L)⟩) s s'

lemma noResetRowSum_def {S : Type*} [Fintype S] [DecidableEq S] {M L : ℕ} [NeZero L]
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M))
    (j : ℕ) (r : Fin L) (s : S) :
    noResetRowSum ch vSeq j r s =
      ∑ s' : S,
        wordProduct ch (fun t : Fin j ↦ vSeq ⟨(r.1 + t.1) % L, Nat.mod_lt _ (NeZero.pos L)⟩)
          s s' := rfl

lemma noResetRowSum_zero {S : Type*} [Fintype S] [DecidableEq S] {M L : ℕ} [NeZero L]
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M)) (r : Fin L) (s : S) :
    noResetRowSum ch vSeq 0 r s = 1 := by
  simp [noResetRowSum_def, wordProduct_zero, Matrix.one_apply]

lemma noResetRowSum_nonneg {S : Type*} [Fintype S] [DecidableEq S] {M L : ℕ} [NeZero L]
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M))
    (j : ℕ) (r : Fin L) (s : S) :
    0 ≤ noResetRowSum ch vSeq j r s :=
  Finset.sum_nonneg fun s' _ ↦ wordProduct_nonneg ch _ s s'

lemma noResetRowSum_le_one {S : Type*} [Fintype S] [DecidableEq S] {M L : ℕ} [NeZero L]
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M))
    (j : ℕ) (r : Fin L) (s : S) :
    noResetRowSum ch vSeq j r s ≤ 1 :=
  (wordProduct_isRowSubstochastic ch _).rowSum_le_one s

lemma noResetRowSum_succ {S : Type*} [Fintype S] [DecidableEq S] {M L : ℕ} [NeZero L]
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M))
    (j : ℕ) (r : Fin L) (s : S) :
    noResetRowSum ch vSeq (j + 1) r s =
      ∑ s_cur : S, ch.transMat s s_cur * ch.dropProb s_cur (vSeq r s) *
        noResetRowSum ch vSeq j ⟨(r.1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ s_cur := by
  let r' : Fin L := ⟨(r.1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩
  let vFull : Fin (j + 1) → (S → Fin M) :=
    fun t ↦ vSeq ⟨(r.1 + t.1) % L, Nat.mod_lt _ (NeZero.pos L)⟩
  let vTail : Fin j → (S → Fin M) :=
    fun t ↦ vSeq ⟨(r'.1 + t.1) % L, Nat.mod_lt _ (NeZero.pos L)⟩
  have hcons : vFull = Fin.cons (vSeq r) vTail := by
    ext t
    refine Fin.cases ?_ (fun u ↦ ?_) t
    · simp only [vFull, Fin.cons_zero, Fin.val_zero, Nat.add_zero]
      congr 2
      apply Fin.ext
      exact Nat.mod_eq_of_lt r.2
    · simp only [vFull, vTail, r', Fin.cons_succ, Fin.val_succ]
      congr 2
      apply Fin.ext
      change (r.1 + (u.1 + 1)) % L = ((r.1 + 1) % L + u.1) % L
      calc (r.1 + (u.1 + 1)) % L
          = ((r.1 + 1) + u.1) % L := by rw [← Nat.add_assoc, Nat.add_right_comm r.1 u.1 1]
        _ = ((r.1 + 1) % L + u.1) % L := by
            simp only [Nat.add_mod, Nat.mod_mod]
  rw [noResetRowSum_def]
  change ∑ s' : S, wordProduct ch vFull s s' = _
  rw [hcons, wordProduct_succ_cons]
  calc ∑ s' : S, (errMatrix ch (vSeq r) * wordProduct ch vTail) s s'
      = ∑ s' : S, ∑ s_cur : S, errMatrix ch (vSeq r) s s_cur * wordProduct ch vTail s_cur s' := by
          refine Finset.sum_congr rfl fun s' _ ↦ Matrix.mul_apply
    _ = ∑ s_cur : S, ∑ s' : S, errMatrix ch (vSeq r) s s_cur * wordProduct ch vTail s_cur s' :=
          Finset.sum_comm
    _ = ∑ s_cur : S, errMatrix ch (vSeq r) s s_cur * ∑ s' : S, wordProduct ch vTail s_cur s' := by
          refine Finset.sum_congr rfl fun s_cur _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ s_cur : S, ch.transMat s s_cur * ch.dropProb s_cur (vSeq r s) *
          noResetRowSum ch vSeq j r' s_cur := by
          refine Finset.sum_congr rfl fun s_cur _ ↦ ?_
          rw [errMatrix_apply, noResetRowSum_def]

private lemma wordProduct_add {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (a b : ℕ) (v : Fin (a + b) → (S → Fin M)) :
    wordProduct ch v =
      wordProduct ch (fun t : Fin a ↦ v ⟨t.1, by omega⟩) *
        wordProduct ch (fun t : Fin b ↦ v ⟨a + t.1, by omega⟩) := by
  rw [wordProduct_def, wordProduct_def, wordProduct_def, ← List.prod_append]
  congr 1
  refine List.ext_getElem ?_ fun i h1 h2 ↦ ?_
  · simp [List.length_ofFn]
  · simp only [List.length_ofFn] at h1
    by_cases hia : i < a
    · rw [List.getElem_append_left (by simpa [List.length_ofFn] using hia)]
      simp [List.getElem_ofFn]
    · rw [List.getElem_append_right (by simpa [List.length_ofFn] using le_of_not_gt hia)]
      simp only [List.getElem_ofFn, List.length_ofFn]
      congr 2
      apply Fin.ext
      dsimp only
      omega

private lemma wordProduct_congr {S : Type*} [Fintype S] [DecidableEq S] {M k : ℕ}
    (ch : MarkovFadingChannel S M) {v₁ v₂ : Fin k → (S → Fin M)} (h : ∀ t, v₁ t = v₂ t) :
    wordProduct ch v₁ = wordProduct ch v₂ := by
  have heq : v₁ = v₂ := funext h
  subst heq
  rfl

private lemma wordProduct_periodic_block {S : Type*} [Fintype S] [DecidableEq S] {M L : ℕ}
    (hL : 0 < L) (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M)) (q : ℕ) :
    wordProduct ch (fun t : Fin (q * L) ↦ vSeq ⟨t.1 % L, Nat.mod_lt t.1 hL⟩) =
      (wordProduct ch vSeq) ^ q := by
  induction q with
  | zero =>
    simp [wordProduct_def]
  | succ q ih =>
    have hsplit : (q + 1) * L = L + q * L := by ring
    let v : Fin (L + q * L) → (S → Fin M) :=
      fun t ↦ vSeq ⟨t.1 % L, Nat.mod_lt t.1 hL⟩
    have heq0 :
        wordProduct ch (fun t : Fin ((q + 1) * L) ↦ vSeq ⟨t.1 % L, Nat.mod_lt t.1 hL⟩) =
        wordProduct ch v := by
      have h1 : ∀ n (hn : n = L + q * L),
          wordProduct ch (fun t : Fin n ↦ vSeq ⟨t.1 % L, Nat.mod_lt t.1 hL⟩) =
            wordProduct ch v := by
        rintro _ rfl
        rfl
      exact h1 ((q + 1) * L) hsplit
    rw [heq0, wordProduct_add ch L (q * L) v]
    have hhead : wordProduct ch (fun t : Fin L ↦ v ⟨t.1, by omega⟩) = wordProduct ch vSeq := by
      refine wordProduct_congr ch fun t ↦ ?_
      dsimp only [v]
      congr 1
      apply Fin.ext
      exact Nat.mod_eq_of_lt t.2
    have htail : wordProduct ch (fun t : Fin (q * L) ↦ v ⟨L + t.1, by omega⟩) =
        (wordProduct ch vSeq) ^ q := by
      refine (wordProduct_congr ch fun t ↦ ?_).trans ih
      dsimp only [v]
      congr 1
      apply Fin.ext
      dsimp only
      rw [Nat.add_comm L t.1, Nat.add_mod_right]
    rw [hhead, htail, pow_succ']

/-- Uniform geometric bound on `noResetRowSum ch vSeq j r s` whenever `vSeq : Fin L → (S → Fin M)`
satisfies `perronRoot (wordProduct ch vSeq) < θ ^ L`. -/
theorem exists_noResetRowSum_le {S : Type*} [Fintype S] [DecidableEq S] {M L : ℕ} [NeZero L]
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M)) {θ : ℝ}
    (hθ_nn : 0 ≤ θ) (hperron : perronRoot (wordProduct ch vSeq) < θ ^ L) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (j : ℕ) (r : Fin L) (s : S),
      noResetRowSum ch vSeq j r s ≤ C₀ * θ ^ j := by
  have hL_pos : 0 < L := NeZero.pos L
  have hθ_pos : 0 < θ := by
    by_contra hle
    have hθ0 : θ = 0 := le_antisymm (not_lt.mp hle) hθ_nn
    rw [hθ0, zero_pow hL_pos.ne'] at hperron
    exact not_lt.mpr (perronRoot_nonneg _) hperron
  obtain ⟨C, hC_pos, ρ, hρ_mem, hbound⟩ :=
    Matrix.exists_norm_pow_le_of_perronRoot_lt hperron
  have hρ_le : ρ ≤ θ ^ L := hρ_mem.2.le
  let m₀ : ℝ := min θ 1
  have hm₀_pos : 0 < m₀ := lt_min hθ_pos zero_lt_one
  have hm₀_le_θ : m₀ ≤ θ := min_le_left θ 1
  have hm₀_le_one : m₀ ≤ 1 := min_le_right θ 1
  let d : ℝ := (Fintype.card S : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  let C₀ : ℝ := max 1 (d * C / m₀ ^ (2 * L))
  have hC₀_ge : 1 ≤ C₀ := le_max_left 1 _
  refine ⟨C₀, hC₀_ge, fun j r s ↦ ?_⟩
  let a : ℕ := (L - r.1) % L
  have ha_lt : a < L := Nat.mod_lt _ hL_pos
  have hra_dvd : L ∣ r.1 + a := by
    have hr_lt : r.1 < L := r.2
    by_cases hr0 : r.1 = 0
    · simp [a, hr0]
    · have ha_eq : a = L - r.1 := Nat.mod_eq_of_lt (by omega)
      rw [ha_eq]
      have : r.1 + (L - r.1) = L := by omega
      rw [this]
  by_cases hja : j < a
  · calc noResetRowSum ch vSeq j r s ≤ 1 := noResetRowSum_le_one ch vSeq j r s
      _ ≤ (d * C / m₀ ^ (2 * L)) * (m₀ / θ) ^ j * θ ^ j := by
          have hpow_ge : m₀ ^ (2 * L) ≤ m₀ ^ j :=
            pow_le_pow_of_le_one hm₀_pos.le hm₀_le_one (by omega)
          have hdiv_ge : 1 ≤ (1 / m₀ ^ (2 * L)) * m₀ ^ j := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hm₀_pos _), one_mul]
            exact hpow_ge
          have hdC : 1 ≤ d * C := by
            have hd1 : 1 ≤ d := by
              have _ : Nonempty S := ⟨s⟩
              exact Nat.one_le_cast.mpr Fintype.card_pos
            have h0 := hbound 0 s s
            simp at h0
            nlinarith
          have hmain : 1 ≤ (d * C / m₀ ^ (2 * L)) * m₀ ^ j := by
            calc (1 : ℝ) ≤ (1 / m₀ ^ (2 * L)) * m₀ ^ j := hdiv_ge
              _ = 1 * m₀ ^ j / m₀ ^ (2 * L) := by ring
              _ ≤ (d * C) * m₀ ^ j / m₀ ^ (2 * L) := by gcongr
              _ = (d * C / m₀ ^ (2 * L)) * m₀ ^ j := by ring
          calc (1 : ℝ) ≤ (d * C / m₀ ^ (2 * L)) * m₀ ^ j := hmain
            _ = (d * C / m₀ ^ (2 * L)) * (m₀ / θ) ^ j * θ ^ j := by
                rw [div_pow m₀ θ j, mul_assoc, div_mul_cancel₀ _ (pow_pos hθ_pos _).ne']
      _ ≤ C₀ * 1 * θ ^ j := by
          gcongr
          · exact le_max_right 1 _
          · exact pow_le_one₀ (div_nonneg hm₀_pos.le hθ_pos.le)
              ((div_le_one hθ_pos).mpr hm₀_le_θ)
      _ = C₀ * θ ^ j := by ring
  · have ha_le_j : a ≤ j := not_lt.mp hja
    let q : ℕ := (j - a) / L
    let b : ℕ := (j - a) % L
    have hj_eq : j = a + (q * L + b) := by
      have hdiv : L * q + b = j - a := Nat.div_add_mod (j - a) L
      rw [Nat.mul_comm L q] at hdiv
      dsimp only [q, b] at hdiv ⊢
      omega
    let vFull : Fin (a + (q * L + b)) → (S → Fin M) :=
      fun t ↦ vSeq ⟨(r.1 + t.1) % L, Nat.mod_lt _ hL_pos⟩
    let P_pref : Matrix S S ℝ :=
      wordProduct ch (fun t : Fin a ↦ vFull ⟨t.1, by omega⟩)
    let P_mid : Matrix S S ℝ :=
      wordProduct ch (fun t : Fin (q * L) ↦ vFull ⟨a + t.1, by omega⟩)
    let P_suff : Matrix S S ℝ :=
      wordProduct ch (fun t : Fin b ↦ vFull ⟨a + (q * L + t.1), by omega⟩)
    have hprod_split :
        wordProduct ch (fun t : Fin j ↦ vSeq ⟨(r.1 + t.1) % L, Nat.mod_lt _ hL_pos⟩) =
        P_pref * (P_mid * P_suff) := by
      have hcast : ∀ n (hn : n = a + (q * L + b)),
          wordProduct ch (fun t : Fin n ↦ vSeq ⟨(r.1 + t.1) % L, Nat.mod_lt _ hL_pos⟩) =
            wordProduct ch vFull := by
        rintro _ rfl
        rfl
      rw [hcast j hj_eq, wordProduct_add ch a (q * L + b) vFull]
      congr 1
      exact wordProduct_add ch (q * L) b (fun t : Fin (q * L + b) ↦ vFull ⟨a + t.1, by omega⟩)
    have hP_mid_eq : P_mid = (wordProduct ch vSeq) ^ q := by
      refine (wordProduct_congr ch fun t ↦ ?_).trans (wordProduct_periodic_block hL_pos ch vSeq q)
      dsimp only [vFull]
      congr 1
      apply Fin.ext
      dsimp only
      obtain ⟨m, hm⟩ := hra_dvd
      have heq : r.1 + (a + t.1) = t.1 + L * m := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    have hpref_stoch : P_pref.IsRowSubstochastic := wordProduct_isRowSubstochastic ch _
    have hsuff_stoch : P_suff.IsRowSubstochastic := wordProduct_isRowSubstochastic ch _
    have hmid_nn : ∀ i k, 0 ≤ P_mid i k := wordProduct_nonneg ch _
    have hpm_nn : ∀ i k, 0 ≤ (P_pref * P_mid) i k := fun i k ↦
      Finset.sum_nonneg fun u _ ↦ mul_nonneg (hpref_stoch.nonneg i u) (hmid_nn u k)
    have hrow_le_pm : noResetRowSum ch vSeq j r s ≤ ∑ k : S, (P_pref * P_mid) s k := by
      rw [noResetRowSum_def, hprod_split, ← Matrix.mul_assoc]
      exact hsuff_stoch.rowSum_mul_le hpm_nn s
    have hpm_sum_le : ∑ k : S, (P_pref * P_mid) s k ≤ d * (C * ρ ^ q) := by
      calc ∑ k : S, (P_pref * P_mid) s k
          = ∑ k : S, ∑ u : S, P_pref s u * P_mid u k :=
            Finset.sum_congr rfl fun k _ ↦ Matrix.mul_apply
        _ = ∑ u : S, P_pref s u * ∑ k : S, P_mid u k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ u : S, P_pref s u * (d * (C * ρ ^ q)) := by
            refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (hpref_stoch.nonneg s u)
            calc ∑ k : S, P_mid u k
                ≤ ∑ _k : S, C * ρ ^ q := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  rw [hP_mid_eq]
                  exact (le_abs_self _).trans (hbound q u k)
              _ = d * (C * ρ ^ q) := by
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d]
        _ = (∑ u : S, P_pref s u) * (d * (C * ρ ^ q)) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (d * (C * ρ ^ q)) :=
            mul_le_mul_of_nonneg_right (hpref_stoch.rowSum_le_one s)
              (mul_nonneg hd_nn (mul_nonneg hC_pos.le (pow_nonneg hρ_mem.1.le q)))
        _ = d * (C * ρ ^ q) := one_mul _
    have hρq_le : ρ ^ q ≤ θ ^ (q * L) := by
      calc ρ ^ q ≤ (θ ^ L) ^ q := pow_le_pow_left₀ hρ_mem.1.le hρ_le q
        _ = θ ^ (L * q) := (pow_mul θ L q).symm
        _ = θ ^ (q * L) := by rw [mul_comm L q]
    have hθ_pow_bound : θ ^ (q * L) ≤ (1 / m₀ ^ (2 * L)) * θ ^ j := by
      have hb_lt : b < L := Nat.mod_lt _ hL_pos
      have hab_le : a + b ≤ 2 * L := by omega
      have hm₀_pow : m₀ ^ (2 * L) ≤ m₀ ^ (a + b) :=
        pow_le_pow_of_le_one hm₀_pos.le hm₀_le_one hab_le
      have hm₀_θ : m₀ ^ (a + b) ≤ θ ^ (a + b) :=
        pow_le_pow_left₀ hm₀_pos.le hm₀_le_θ (a + b)
      have hj_eq' : j = q * L + (a + b) := by omega
      have hj_split : θ ^ j = θ ^ (q * L) * θ ^ (a + b) := by
        rw [hj_eq', pow_add]
      rw [hj_split, one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hm₀_pos _)]
      exact mul_le_mul_of_nonneg_left (hm₀_pow.trans hm₀_θ) (pow_nonneg hθ_pos.le _)
    calc noResetRowSum ch vSeq j r s
        ≤ d * (C * ρ ^ q) := hrow_le_pm.trans hpm_sum_le
      _ ≤ d * (C * θ ^ (q * L)) := by gcongr
      _ ≤ d * (C * ((1 / m₀ ^ (2 * L)) * θ ^ j)) := by gcongr
      _ = (d * C / m₀ ^ (2 * L)) * θ ^ j := by ring
      _ ≤ C₀ * θ ^ j := by
          gcongr
          exact le_max_right 1 _

end WordProductGeometricDecay

section NoResetTailBound

private lemma sensorOutcomePMF_none_true {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) :
    sensorOutcomePMF ch s_cur none true = 0 := by
  have hsum : ∑ b : Bool, sensorOutcomePMF ch s_cur none b = 1 := by
    simpa [tsum_fintype] using (sensorOutcomePMF ch s_cur none).tsum_coe
  rw [Fintype.sum_bool, sensorOutcomePMF_none] at hsum
  exact WithTop.add_right_cancel ENNReal.one_ne_top (hsum.trans (zero_add 1).symm)

private lemma mem_support_closedLoopDist_props {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (st : (Fin N → ℕ) × S)
    (n₀ : Fin N) (k : ℕ) {st' : (Fin N → ℕ) × S}
    (hmem : st' ∈ (closedLoopDist ch π (PMF.pure st) k).support) :
    (st'.1 n₀ = st.1 n₀ + k ∨ st'.1 n₀ ≤ k) ∧
      ((∀ i, 1 ≤ st.1 i) → ∀ i, 1 ≤ st'.1 i) := by
  induction k generalizing st st' with
  | zero =>
    rw [closedLoopDist_zero, PMF.mem_support_pure_iff] at hmem
    subst hmem
    exact ⟨Or.inl (Nat.add_zero _), fun h ↦ h⟩
  | succ k ih =>
    rw [closedLoopDist_succ_pure, PMF.mem_support_bind_iff] at hmem
    obtain ⟨st₁, hst₁_mem, hst'_mem⟩ := hmem
    rw [closedLoopStepPMF_def, PMF.mem_support_bind_iff] at hst₁_mem
    obtain ⟨s_cur, _, hmap_mem⟩ := hst₁_mem
    rw [PMF.mem_support_map_iff] at hmap_mem
    obtain ⟨γ, _, hγ_eq⟩ := hmap_mem
    obtain ⟨ih1, ih2⟩ := ih st₁ hst'_mem
    have hpos1 : (∀ i, 1 ≤ st.1 i) → ∀ i, 1 ≤ st₁.1 i := by
      intro hpos i
      rw [← hγ_eq]
      dsimp only
      by_cases hγi : γ i
      · simp [hγi]
      · simp only [hγi, Bool.false_eq_true, ↓reduceIte]
        have := hpos i
        omega
    refine ⟨?_, fun hpos i ↦ ih2 (hpos1 hpos) i⟩
    have hn₀_step : st₁.1 n₀ = if γ n₀ then 1 else st.1 n₀ + 1 := by
      rw [← hγ_eq]
    by_cases hγn₀ : γ n₀
    · simp only [hn₀_step, hγn₀, ↓reduceIte] at ih1
      rcases ih1 with h1 | h2
      · right; omega
      · right; omega
    · simp only [hn₀_step, hγn₀, Bool.false_eq_true, ↓reduceIte] at ih1
      rcases ih1 with h1 | h2
      · left; omega
      · right; omega

private lemma mem_support_closedLoopStepPMF_single {S : Type*} [Fintype S] [DecidableEq S]
    {N M : ℕ} (ch : MarkovFadingChannel S M) (π : Policy N M S) (st : (Fin N → ℕ) × S)
    (n_sched : Fin N) (m : Fin M) (hpi : π st.1 st.2 = AdmissibleAction.single N M n_sched m)
    {st₁ : (Fin N → ℕ) × S} (hmem : st₁ ∈ (closedLoopStepPMF ch π st).support) :
    st₁ = (fun i ↦ if i = n_sched then st₁.1 n_sched else st.1 i + 1, st₁.2) := by
  rw [closedLoopStepPMF_def, PMF.mem_support_bind_iff] at hmem
  obtain ⟨s_cur, _, hmap_mem⟩ := hmem
  rw [PMF.mem_support_map_iff] at hmap_mem
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := hmap_mem
  rw [← hγ_eq]
  ext i
  · dsimp only
    by_cases hin : i = n_sched
    · subst hin; simp
    · simp only [hin, ↓reduceIte]
      have hassign : (π st.1 st.2).assign i = none := by
        rw [hpi]
        exact AdmissibleAction.single_assign_ne N M hin m
      have hγi_false : γ i = false := by
        by_contra htrue
        have hγi : γ i = true := Bool.eq_true_of_not_eq_false htrue
        have hprod0 : jointOutcomePMF ch s_cur (π st.1 st.2) γ = 0 := by
          rw [jointOutcomePMF_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rw [hassign, hγi, sensorOutcomePMF_none_true]
        exact (PMF.mem_support_iff _ _).mp hγ_mem hprod0
      simp [hγi_false]
  · rfl

private lemma lintegral_closedLoopStepPMF_single {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (st : (Fin N → ℕ) × S)
    (n_sched : Fin N) (m : Fin M) (hpi : π st.1 st.2 = AdmissibleAction.single N M n_sched m)
    (F : ((Fin N → ℕ) × S) → ℝ≥0∞) :
    ∫⁻ st₁, F st₁ ∂(closedLoopStepPMF ch π st).toMeasure =
      ∑ s_cur : S, ENNReal.ofReal (ch.transMat st.2 s_cur) *
        (ENNReal.ofReal (1 - ch.dropProb s_cur m) *
            F (fun i ↦ if i = n_sched then 1 else st.1 i + 1, s_cur) +
         ENNReal.ofReal (ch.dropProb s_cur m) *
            F (fun i ↦ st.1 i + 1, s_cur)) := by
  let g : ℕ → S → ℝ≥0∞ :=
    fun a s₁ ↦ F (fun i ↦ if i = n_sched then a else st.1 i + 1, s₁)
  have hcongr :
      ∫⁻ st₁, F st₁ ∂(closedLoopStepPMF ch π st).toMeasure =
      ∫⁻ st₁, g (st₁.1 n_sched) st₁.2 ∂(closedLoopStepPMF ch π st).toMeasure := by
    rw [lintegral_toMeasure_eq_tsum, lintegral_toMeasure_eq_tsum]
    refine tsum_congr fun st₁ ↦ ?_
    by_cases h0 : closedLoopStepPMF ch π st st₁ = 0
    · simp [h0]
    · have hmem : st₁ ∈ (closedLoopStepPMF ch π st).support :=
        (PMF.mem_support_iff _ _).mpr h0
      have heq := mem_support_closedLoopStepPMF_single ch π st n_sched m hpi hmem
      have hF : F st₁ = g (st₁.1 n_sched) st₁.2 := by
        dsimp only [g]
        exact congr_arg F heq
      rw [hF]
  rw [hcongr, lintegral_closedLoopStepPMF_sensor ch π st n_sched g]
  refine Finset.sum_congr rfl fun s_cur _ ↦ ?_
  rw [MarkovFadingChannel.channelPMF_apply, hpi, AdmissibleAction.single_assign_self,
    sensorOutcomePMF_some_true, sensorOutcomePMF_some_false]
  have h1 : g 1 s_cur = F (fun i ↦ if i = n_sched then 1 else st.1 i + 1, s_cur) := rfl
  have h2 : g (st.1 n_sched + 1) s_cur = F (fun i ↦ st.1 i + 1, s_cur) := by
    dsimp only [g]
    refine congr_arg (fun φ ↦ F (φ, s_cur)) (funext fun i ↦ ?_)
    by_cases hin : i = n_sched
    · subst hin; simp
    · simp [hin]
  rw [h1, h2]

private lemma lintegral_noReset_base_zero {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M L : ℕ} [NeZero N] [NeZero L]
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M)) (n₀ : Fin N) :
    ∀ (k : ℕ) (st : (Fin N → ℕ) × S), (∀ i, 1 ≤ st.1 i) → turnsLeft st.1 n₀ = 0 →
      ∫⁻ st', (if st'.1 n₀ = st.1 n₀ + k then 1 else 0)
        ∂(closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure st) k).toMeasure ≤
        ENNReal.ofReal (noResetRowSum ch vSeq k (turnPhase L st.1) st.2) := by
  intro k
  induction k with
  | zero =>
    intro st _ _
    rw [closedLoopDist_zero, PMF.toMeasure_pure, lintegral_dirac' _ (measurable_of_countable _),
      noResetRowSum_zero, ENNReal.ofReal_one]
    simp
  | succ k ih =>
    intro st hpos hturns
    have hsched : scheduledSensor st.1 = n₀ := (turnsLeft_eq_zero_iff st.1 n₀).mp hturns
    have hpi : persistentSerialPolicy L vSeq st.1 st.2 =
        AdmissibleAction.single N M n₀ (vSeq (turnPhase L st.1) st.2) := by
      rw [persistentSerialPolicy_def, hsched]
    rw [closedLoopDist_succ_pure, lintegral_toMeasure_bind, ← lintegral_toMeasure_eq_tsum,
      lintegral_closedLoopStepPMF_single ch _ st n₀ _ hpi]
    have htrue_zero : ∀ s_cur : S,
        ∫⁻ st', (if st'.1 n₀ = st.1 n₀ + (k + 1) then 1 else 0)
          ∂(closedLoopDist ch (persistentSerialPolicy L vSeq)
            (PMF.pure (fun i ↦ if i = n₀ then 1 else st.1 i + 1, s_cur)) k).toMeasure = 0 := by
      intro s_cur
      rw [lintegral_toMeasure_eq_tsum]
      refine tsum_eq_zero_iff.mpr fun st' ↦ ?_
      by_cases h0 : closedLoopDist ch (persistentSerialPolicy L vSeq)
          (PMF.pure (fun i ↦ if i = n₀ then 1 else st.1 i + 1, s_cur)) k st' = 0
      · simp [h0]
      · have hmem := (PMF.mem_support_iff _ _).mpr h0
        have hprop := (mem_support_closedLoopDist_props ch (persistentSerialPolicy L vSeq)
          (fun i ↦ if i = n₀ then 1 else st.1 i + 1, s_cur) n₀ k hmem).1
        simp only [↓reduceIte] at hprop
        have hn₀_pos : 1 ≤ st.1 n₀ := hpos n₀
        have hne : st'.1 n₀ ≠ st.1 n₀ + (k + 1) := by omega
        simp [hne]
    have hfalse_le : ∀ s_cur : S,
        (∫⁻ st', (if st'.1 n₀ = st.1 n₀ + (k + 1) then 1 else 0)
          ∂(closedLoopDist ch (persistentSerialPolicy L vSeq)
            (PMF.pure (fun i ↦ st.1 i + 1, s_cur)) k).toMeasure) ≤
        ENNReal.ofReal
          (noResetRowSum ch vSeq k ⟨((turnPhase L st.1).1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩
            s_cur) := by
      intro s_cur
      let st₁ : (Fin N → ℕ) × S := (fun i ↦ st.1 i + 1, s_cur)
      have hpos₁ : ∀ i, 1 ≤ st₁.1 i := fun i ↦ by dsimp only [st₁]; omega
      have hturns₁ : turnsLeft st₁.1 n₀ = 0 := by
        dsimp only [st₁]
        rwa [turnsLeft_add_one]
      have heq_target : ∀ st' : (Fin N → ℕ) × S,
          (if st'.1 n₀ = st.1 n₀ + (k + 1) then (1 : ℝ≥0∞) else 0) =
          (if st'.1 n₀ = st₁.1 n₀ + k then (1 : ℝ≥0∞) else 0) := by
        intro st'
        dsimp only [st₁]
        have : st.1 n₀ + (k + 1) = (st.1 n₀ + 1) + k := by omega
        rw [this]
      simp_rw [heq_target]
      calc ∫⁻ st', (if st'.1 n₀ = st₁.1 n₀ + k then 1 else 0)
            ∂(closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure st₁) k).toMeasure
          ≤ ENNReal.ofReal (noResetRowSum ch vSeq k (turnPhase L st₁.1) st₁.2) :=
            ih st₁ hpos₁ hturns₁
        _ = ENNReal.ofReal
              (noResetRowSum ch vSeq k
                ⟨((turnPhase L st.1).1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ s_cur) := by
            dsimp only [st₁]
            rw [turnPhase_add_one L hpos]
    rw [noResetRowSum_succ, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_le_sum fun s_cur _ ↦ ?_
      rw [htrue_zero s_cur, mul_zero, zero_add]
      have hdrop_nn : 0 ≤ ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2) :=
        (ch.drop_mem_icc s_cur _).1
      have htr_nn : 0 ≤ ch.transMat st.2 s_cur := ch.trans_stoch.nonneg _ _
      have hrow_nn : 0 ≤ noResetRowSum ch vSeq k
          ⟨((turnPhase L st.1).1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ s_cur :=
        noResetRowSum_nonneg ch vSeq k _ s_cur
      rw [ENNReal.ofReal_mul (mul_nonneg htr_nn hdrop_nn), ENNReal.ofReal_mul htr_nn, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hfalse_le s_cur) zero_le) zero_le
    · intro s_cur _
      exact mul_nonneg (mul_nonneg (ch.trans_stoch.nonneg _ _) (ch.drop_mem_icc s_cur _).1)
        (noResetRowSum_nonneg ch vSeq k _ s_cur)

private lemma geom_conv_le {θ r : ℝ} (hθ_nn : 0 ≤ θ) (hθr : θ < r) (k : ℕ) :
    ∑ j ∈ Finset.range k, θ ^ j * r ^ (k - 1 - j) ≤ r ^ k / (r - θ) := by
  have hr_pos : 0 < r := lt_of_le_of_lt hθ_nn hθr
  have hsub_pos : 0 < r - θ := sub_pos.mpr hθr
  rw [le_div_iff₀ hsub_pos]
  have htel : (∑ j ∈ Finset.range k, θ ^ j * r ^ (k - 1 - j)) * (r - θ) = r ^ k - θ ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hsplit : ∑ x ∈ Finset.range k, θ ^ x * r ^ (k + 1 - 1 - x) =
          r * ∑ x ∈ Finset.range k, θ ^ x * r ^ (k - 1 - x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxk : x < k := Finset.mem_range.mp hx
        have hexp : k + 1 - 1 - x = (k - 1 - x) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      have hlast : k + 1 - 1 - k = 0 := by omega
      rw [hsplit, hlast, pow_zero, mul_one, add_mul, mul_assoc, ih, pow_succ, pow_succ]
      ring
  rw [htel]
  exact sub_le_self _ (pow_nonneg hθ_nn k)

private lemma lintegral_noReset_step_bound {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M L : ℕ} [NeZero N] [NeZero L]
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M)) (n₀ : Fin N)
    {m : ℕ} {K_m r : ℝ} (hK_pos : 0 < K_m) (hr_pos : 0 < r)
    (hIH : ∀ (k : ℕ) (st : (Fin N → ℕ) × S), (∀ i, 1 ≤ st.1 i) → turnsLeft st.1 n₀ ≤ m →
      ∫⁻ st', (if st'.1 n₀ = st.1 n₀ + k then 1 else 0)
        ∂(closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure st) k).toMeasure ≤
        ENNReal.ofReal (K_m * r ^ k)) :
    ∀ (k : ℕ) (st : (Fin N → ℕ) × S), (∀ i, 1 ≤ st.1 i) → turnsLeft st.1 n₀ = m + 1 →
      ∫⁻ st', (if st'.1 n₀ = st.1 n₀ + k then 1 else 0)
        ∂(closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure st) k).toMeasure ≤
        ENNReal.ofReal
          (noResetRowSum ch vSeq k (turnPhase L st.1) st.2 +
            ∑ j ∈ Finset.range k,
              noResetRowSum ch vSeq j (turnPhase L st.1) st.2 * (K_m * r ^ (k - 1 - j))) := by
  intro k
  induction k with
  | zero =>
    intro st _ _
    rw [closedLoopDist_zero, PMF.toMeasure_pure, lintegral_dirac' _ (measurable_of_countable _)]
    simp [noResetRowSum_zero]
  | succ k ih =>
    intro st hpos hturns
    let n_sched : Fin N := scheduledSensor st.1
    have hne : n_sched ≠ n₀ := by
      intro heq
      have := (turnsLeft_eq_zero_iff st.1 n₀).mpr heq
      omega
    have hpi : persistentSerialPolicy L vSeq st.1 st.2 =
        AdmissibleAction.single N M n_sched (vSeq (turnPhase L st.1) st.2) := rfl
    rw [closedLoopDist_succ_pure, lintegral_toMeasure_bind, ← lintegral_toMeasure_eq_tsum,
      lintegral_closedLoopStepPMF_single ch _ st n_sched _ hpi]
    have htrue_le : ∀ s_cur : S,
        (∫⁻ st', (if st'.1 n₀ = st.1 n₀ + (k + 1) then 1 else 0)
          ∂(closedLoopDist ch (persistentSerialPolicy L vSeq)
            (PMF.pure (fun i ↦ if i = n_sched then 1 else st.1 i + 1, s_cur)) k).toMeasure) ≤
        ENNReal.ofReal (K_m * r ^ k) := by
      intro s_cur
      let st₁ : (Fin N → ℕ) × S := (fun i ↦ if i = n_sched then 1 else st.1 i + 1, s_cur)
      have hpos₁ : ∀ i, 1 ≤ st₁.1 i := fun i ↦ by
        dsimp only [st₁]
        by_cases hi : i = n_sched
        · simp [hi]
        · have := hpos i; simp only [hi, ↓reduceIte]; omega
      have hturns₁ : turnsLeft st₁.1 n₀ ≤ m := by
        have hstep : scheduledSensor st₁.1 =
            ⟨(n_sched.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ :=
          scheduledSensor_update_reset hpos n_sched
        have hdec := turnsLeft_succ_mod n₀ hne hstep
        omega
      have heq_target : ∀ st' : (Fin N → ℕ) × S,
          (if st'.1 n₀ = st.1 n₀ + (k + 1) then (1 : ℝ≥0∞) else 0) =
          (if st'.1 n₀ = st₁.1 n₀ + k then (1 : ℝ≥0∞) else 0) := by
        intro st'
        dsimp only [st₁]
        have hn₀_ne : n₀ ≠ n_sched := Ne.symm hne
        simp only [hn₀_ne, ↓reduceIte]
        have : st.1 n₀ + (k + 1) = (st.1 n₀ + 1) + k := by omega
        rw [this]
      simp_rw [heq_target]
      exact hIH k st₁ hpos₁ hturns₁
    have hfalse_le : ∀ s_cur : S,
        (∫⁻ st', (if st'.1 n₀ = st.1 n₀ + (k + 1) then 1 else 0)
          ∂(closedLoopDist ch (persistentSerialPolicy L vSeq)
            (PMF.pure (fun i ↦ st.1 i + 1, s_cur)) k).toMeasure) ≤
        ENNReal.ofReal
          (noResetRowSum ch vSeq k
              ⟨((turnPhase L st.1).1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ s_cur +
            ∑ j ∈ Finset.range k,
              noResetRowSum ch vSeq j
                ⟨((turnPhase L st.1).1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ s_cur *
                (K_m * r ^ (k - 1 - j))) := by
      intro s_cur
      let st₁ : (Fin N → ℕ) × S := (fun i ↦ st.1 i + 1, s_cur)
      have hpos₁ : ∀ i, 1 ≤ st₁.1 i := fun i ↦ by dsimp only [st₁]; omega
      have hturns₁ : turnsLeft st₁.1 n₀ = m + 1 := by
        dsimp only [st₁]
        rwa [turnsLeft_add_one]
      have heq_target : ∀ st' : (Fin N → ℕ) × S,
          (if st'.1 n₀ = st.1 n₀ + (k + 1) then (1 : ℝ≥0∞) else 0) =
          (if st'.1 n₀ = st₁.1 n₀ + k then (1 : ℝ≥0∞) else 0) := by
        intro st'
        dsimp only [st₁]
        have : st.1 n₀ + (k + 1) = (st.1 n₀ + 1) + k := by omega
        rw [this]
      simp_rw [heq_target]
      have hstep := ih st₁ hpos₁ hturns₁
      dsimp only [st₁] at hstep
      rwa [turnPhase_add_one L hpos] at hstep
    let r' : Fin L := ⟨((turnPhase L st.1).1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩
    let rhsReal : ℝ :=
      noResetRowSum ch vSeq (k + 1) (turnPhase L st.1) st.2 +
        ∑ j ∈ Finset.range (k + 1),
          noResetRowSum ch vSeq j (turnPhase L st.1) st.2 * (K_m * r ^ (k + 1 - 1 - j))
    have hrhs_eq : rhsReal =
        ∑ s_cur : S, ch.transMat st.2 s_cur *
          (K_m * r ^ k +
           ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2) *
             (noResetRowSum ch vSeq k r' s_cur +
              ∑ j ∈ Finset.range k,
                noResetRowSum ch vSeq j r' s_cur * (K_m * r ^ (k - 1 - j)))) := by
      dsimp only [rhsReal]
      rw [noResetRowSum_succ, Finset.sum_range_succ', noResetRowSum_zero, one_mul,
        Nat.add_sub_cancel, Nat.sub_zero]
      have htail_sum :
          (∑ x ∈ Finset.range k,
            noResetRowSum ch vSeq (x + 1) (turnPhase L st.1) st.2 *
              (K_m * r ^ (k - (x + 1)))) =
          ∑ s_cur : S, ch.transMat st.2 s_cur *
            ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2) *
            ∑ x ∈ Finset.range k, noResetRowSum ch vSeq x r' s_cur * (K_m * r ^ (k - 1 - x)) := by
        simp_rw [noResetRowSum_succ]
        calc ∑ x ∈ Finset.range k,
              (∑ s_cur : S, ch.transMat st.2 s_cur *
                ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2) *
                noResetRowSum ch vSeq x r' s_cur) * (K_m * r ^ (k - (x + 1)))
            = ∑ x ∈ Finset.range k, ∑ s_cur : S,
                ch.transMat st.2 s_cur * ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2) *
                (noResetRowSum ch vSeq x r' s_cur * (K_m * r ^ (k - 1 - x))) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s_cur _ ↦ ?_
              have : k - (x + 1) = k - 1 - x := by omega
              rw [this]
              ring
          _ = ∑ s_cur : S, ∑ x ∈ Finset.range k,
                ch.transMat st.2 s_cur * ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2) *
                (noResetRowSum ch vSeq x r' s_cur * (K_m * r ^ (k - 1 - x))) :=
              Finset.sum_comm
          _ = ∑ s_cur : S, ch.transMat st.2 s_cur *
                ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2) *
                ∑ x ∈ Finset.range k,
                  noResetRowSum ch vSeq x r' s_cur * (K_m * r ^ (k - 1 - x)) := by
              refine Finset.sum_congr rfl fun s_cur _ ↦ (Finset.mul_sum _ _ _).symm
      have hK_sum : K_m * r ^ k = ∑ s_cur : S, ch.transMat st.2 s_cur * (K_m * r ^ k) := by
        rw [← Finset.sum_mul, ch.trans_stoch.row_sum st.2, one_mul]
      calc (∑ s_cur : S, ch.transMat st.2 s_cur *
              ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2) *
              noResetRowSum ch vSeq k r' s_cur) +
            ((∑ x ∈ Finset.range k,
              noResetRowSum ch vSeq (x + 1) (turnPhase L st.1) st.2 *
                (K_m * r ^ (k - (x + 1)))) +
             K_m * r ^ k)
          = (∑ s_cur : S, ch.transMat st.2 s_cur *
              ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2) *
              noResetRowSum ch vSeq k r' s_cur) +
            ((∑ s_cur : S, ch.transMat st.2 s_cur *
              ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2) *
              ∑ x ∈ Finset.range k,
                noResetRowSum ch vSeq x r' s_cur * (K_m * r ^ (k - 1 - x))) +
             (∑ s_cur : S, ch.transMat st.2 s_cur * (K_m * r ^ k))) := by
            conv_lhs => rw [htail_sum, hK_sum]
        _ = ∑ s_cur : S, ch.transMat st.2 s_cur *
              (K_m * r ^ k +
               ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2) *
                 (noResetRowSum ch vSeq k r' s_cur +
                  ∑ j ∈ Finset.range k,
                    noResetRowSum ch vSeq j r' s_cur * (K_m * r ^ (k - 1 - j)))) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s_cur _ ↦ by ring
    change _ ≤ ENNReal.ofReal rhsReal
    rw [hrhs_eq, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_le_sum fun s_cur _ ↦ ?_
      have htr_nn : 0 ≤ ch.transMat st.2 s_cur := ch.trans_stoch.nonneg _ _
      have hd1_nn : 0 ≤ 1 - ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2) :=
        sub_nonneg.mpr (ch.drop_mem_icc s_cur _).2
      have hd2_nn : 0 ≤ ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2) :=
        (ch.drop_mem_icc s_cur _).1
      have hK_nn : 0 ≤ K_m * r ^ k := by positivity
      have hF_nn : 0 ≤ noResetRowSum ch vSeq k r' s_cur +
          ∑ j ∈ Finset.range k,
            noResetRowSum ch vSeq j r' s_cur * (K_m * r ^ (k - 1 - j)) :=
        add_nonneg (noResetRowSum_nonneg ch vSeq k r' s_cur)
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (noResetRowSum_nonneg ch vSeq j r' s_cur)
            (by positivity))
      rw [ENNReal.ofReal_mul htr_nn, ENNReal.ofReal_add hK_nn (mul_nonneg hd2_nn hF_nn),
        ENNReal.ofReal_mul hd2_nn]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le
      · calc ENNReal.ofReal (1 - ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2)) *
              (∫⁻ st', (if st'.1 n₀ = st.1 n₀ + (k + 1) then 1 else 0)
                ∂(closedLoopDist ch (persistentSerialPolicy L vSeq)
                  (PMF.pure (fun i ↦ if i = n_sched then 1 else st.1 i + 1, s_cur)) k).toMeasure)
            ≤ ENNReal.ofReal (1 - ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2)) *
                ENNReal.ofReal (K_m * r ^ k) :=
              mul_le_mul_of_nonneg_left (htrue_le s_cur) zero_le
          _ = ENNReal.ofReal ((1 - ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2)) *
                (K_m * r ^ k)) := (ENNReal.ofReal_mul hd1_nn).symm
          _ ≤ ENNReal.ofReal (K_m * r ^ k) := by
              refine ENNReal.ofReal_le_ofReal ?_
              nlinarith
      · exact mul_le_mul_of_nonneg_left (hfalse_le s_cur) zero_le
    · intro s_cur _
      have htr_nn : 0 ≤ ch.transMat st.2 s_cur := ch.trans_stoch.nonneg _ _
      have hd2_nn : 0 ≤ ch.dropProb s_cur (vSeq (turnPhase L st.1) st.2) :=
        (ch.drop_mem_icc s_cur _).1
      have hK_nn : 0 ≤ K_m * r ^ k := by positivity
      have hF_nn : 0 ≤ noResetRowSum ch vSeq k r' s_cur +
          ∑ j ∈ Finset.range k,
            noResetRowSum ch vSeq j r' s_cur * (K_m * r ^ (k - 1 - j)) :=
        add_nonneg (noResetRowSum_nonneg ch vSeq k r' s_cur)
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (noResetRowSum_nonneg ch vSeq j r' s_cur)
            (by positivity))
      exact mul_nonneg htr_nn (add_nonneg hK_nn (mul_nonneg hd2_nn hF_nn))

/-- Geometric tail bound on no-reset streaks of length `k` from any state with `turnsLeft ≤ m`. -/
theorem exists_noReset_tail_bound_of_turnsLeft_le {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M L : ℕ} [NeZero N] [NeZero L]
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M)) {θ r : ℝ}
    (hθ_nn : 0 ≤ θ) (hθr : θ < r) (hperron : perronRoot (wordProduct ch vSeq) < θ ^ L)
    (n₀ : Fin N) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ) (st : (Fin N → ℕ) × S),
      (∀ i, 1 ≤ st.1 i) → turnsLeft st.1 n₀ ≤ m →
      ∫⁻ st', (if st'.1 n₀ = st.1 n₀ + k then 1 else 0)
        ∂(closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure st) k).toMeasure ≤
        ENNReal.ofReal (K * r ^ k) := by
  obtain ⟨C₀, hC₀_ge, hW⟩ := exists_noResetRowSum_le ch vSeq hθ_nn hperron
  have hr_pos : 0 < r := lt_of_le_of_lt hθ_nn hθr
  induction m with
  | zero =>
    refine ⟨C₀, by positivity, fun k st hpos hturns ↦ ?_⟩
    have hturns0 : turnsLeft st.1 n₀ = 0 := Nat.eq_zero_of_le_zero hturns
    calc ∫⁻ st', (if st'.1 n₀ = st.1 n₀ + k then 1 else 0)
          ∂(closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure st) k).toMeasure
        ≤ ENNReal.ofReal (noResetRowSum ch vSeq k (turnPhase L st.1) st.2) :=
          lintegral_noReset_base_zero ch vSeq n₀ k st hpos hturns0
      _ ≤ ENNReal.ofReal (C₀ * θ ^ k) :=
          ENNReal.ofReal_le_ofReal (hW k (turnPhase L st.1) st.2)
      _ ≤ ENNReal.ofReal (C₀ * r ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          gcongr
  | succ m ih =>
    obtain ⟨K_m, hKm_pos, hIH⟩ := ih
    let K_next : ℝ := max K_m (C₀ * (1 + K_m / (r - θ)))
    have hsub_pos : 0 < r - θ := sub_pos.mpr hθr
    have hKnext_pos : 0 < K_next := lt_of_lt_of_le hKm_pos (le_max_left _ _)
    refine ⟨K_next, hKnext_pos, fun k st hpos hturns ↦ ?_⟩
    rcases Nat.of_le_succ hturns with hle | heq
    · calc ∫⁻ st', (if st'.1 n₀ = st.1 n₀ + k then 1 else 0)
            ∂(closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure st) k).toMeasure
          ≤ ENNReal.ofReal (K_m * r ^ k) := hIH k st hpos hle
        _ ≤ ENNReal.ofReal (K_next * r ^ k) := by
            refine ENNReal.ofReal_le_ofReal ?_
            gcongr
            exact le_max_left _ _
    · have hstep := lintegral_noReset_step_bound ch vSeq n₀ hKm_pos hr_pos hIH k st hpos heq
      have hreal_bound :
          noResetRowSum ch vSeq k (turnPhase L st.1) st.2 +
            ∑ j ∈ Finset.range k,
              noResetRowSum ch vSeq j (turnPhase L st.1) st.2 * (K_m * r ^ (k - 1 - j)) ≤
          K_next * r ^ k := by
        have h1 : noResetRowSum ch vSeq k (turnPhase L st.1) st.2 ≤ C₀ * r ^ k :=
          (hW k (turnPhase L st.1) st.2).trans (by gcongr)
        have h2 : ∑ j ∈ Finset.range k,
              noResetRowSum ch vSeq j (turnPhase L st.1) st.2 * (K_m * r ^ (k - 1 - j)) ≤
            (C₀ * K_m) * (r ^ k / (r - θ)) := by
          calc ∑ j ∈ Finset.range k,
                noResetRowSum ch vSeq j (turnPhase L st.1) st.2 * (K_m * r ^ (k - 1 - j))
              ≤ ∑ j ∈ Finset.range k, (C₀ * θ ^ j) * (K_m * r ^ (k - 1 - j)) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                gcongr
                exact hW j (turnPhase L st.1) st.2
            _ = (C₀ * K_m) * ∑ j ∈ Finset.range k, θ ^ j * r ^ (k - 1 - j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ ≤ (C₀ * K_m) * (r ^ k / (r - θ)) := by
                gcongr
                exact geom_conv_le hθ_nn hθr k
        calc noResetRowSum ch vSeq k (turnPhase L st.1) st.2 +
              ∑ j ∈ Finset.range k,
                noResetRowSum ch vSeq j (turnPhase L st.1) st.2 * (K_m * r ^ (k - 1 - j))
            ≤ C₀ * r ^ k + (C₀ * K_m) * (r ^ k / (r - θ)) := add_le_add h1 h2
          _ = (C₀ * (1 + K_m / (r - θ))) * r ^ k := by ring
          _ ≤ K_next * r ^ k := by
              gcongr
              exact le_max_right _ _
      exact hstep.trans (ENNReal.ofReal_le_ofReal hreal_bound)

/-- Uniform geometric tail bound on the probability that sensor `n₀` has AoI `k + 1` at any
time `t > k` under `persistentSerialPolicy L vSeq`. -/
theorem exists_aoi_eq_succ_bound {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M L : ℕ} [NeZero N] [NeZero L]
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M)) {θ r : ℝ}
    (hθ_nn : 0 ≤ θ) (hθr : θ < r) (hperron : perronRoot (wordProduct ch vSeq) < θ ^ L)
    (n₀ : Fin N) :
    ∃ K : ℝ, 0 < K ∧ ∀ (φ₀ : Fin N → ℕ) (_ : ∀ i, 1 ≤ φ₀ i) (s₀ : S) (t k : ℕ),
      k < t →
      ∫⁻ st', (if st'.1 n₀ = k + 1 then 1 else 0)
        ∂(closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) t).toMeasure ≤
        ENNReal.ofReal (K * r ^ k) := by
  obtain ⟨K, hK_pos, hbound⟩ :=
    exists_noReset_tail_bound_of_turnsLeft_le ch vSeq hθ_nn hθr hperron n₀ N
  refine ⟨K, hK_pos, fun φ₀ hpos₀ s₀ t k hkt ↦ ?_⟩
  have ht_eq : t = (t - k) + k := by omega
  rw [ht_eq, closedLoopDist_add, lintegral_toMeasure_bind]
  have htsum_le :
      (∑' st : (Fin N → ℕ) × S,
        closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) (t - k) st *
          ∫⁻ st', (if st'.1 n₀ = k + 1 then 1 else 0)
            ∂(closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure st) k).toMeasure) ≤
      ∑' st : (Fin N → ℕ) × S,
        closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) (t - k) st *
          ENNReal.ofReal (K * r ^ k) := by
    refine tsum_le_tsum fun st ↦ ?_
    by_cases h0 :
        closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) (t - k) st = 0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hst_mem := (PMF.mem_support_iff _ _).mpr h0
      have hst_pos : ∀ i, 1 ≤ st.1 i :=
        (mem_support_closedLoopDist_props ch (persistentSerialPolicy L vSeq)
          (φ₀, s₀) n₀ (t - k) hst_mem).2 hpos₀
      have hturns_le : turnsLeft st.1 n₀ ≤ N := (turnsLeft_lt st.1 n₀).le
      have hstep := hbound k st hst_pos hturns_le
      have hind_le :
          (∫⁻ st', (if st'.1 n₀ = k + 1 then 1 else 0)
            ∂(closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure st) k).toMeasure) ≤
          ∫⁻ st', (if st'.1 n₀ = st.1 n₀ + k then 1 else 0)
            ∂(closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure st) k).toMeasure := by
        rw [lintegral_toMeasure_eq_tsum, lintegral_toMeasure_eq_tsum]
        refine tsum_le_tsum fun st' ↦ ?_
        by_cases h0' : closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure st) k st' = 0
        · simp [h0']
        · refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hmem' := (PMF.mem_support_iff _ _).mpr h0'
          have hprop := (mem_support_closedLoopDist_props ch (persistentSerialPolicy L vSeq)
            st n₀ k hmem').1
          by_cases h1 : st'.1 n₀ = k + 1
          · have hn₀_ge : 1 ≤ st.1 n₀ := hst_pos n₀
            have hst1 : st.1 n₀ = 1 := by
              rcases hprop with h | h <;> omega
            simp [h1, hst1, Nat.add_comm]
          · simp [h1]
      exact hind_le.trans hstep
  calc (∑' st : (Fin N → ℕ) × S,
          closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) (t - k) st *
            ∫⁻ st', (if st'.1 n₀ = k + 1 then 1 else 0)
              ∂(closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure st) k).toMeasure)
      ≤ ∑' st : (Fin N → ℕ) × S,
          closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) (t - k) st *
            ENNReal.ofReal (K * r ^ k) := htsum_le
    _ = (∑' st : (Fin N → ℕ) × S,
          closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) (t - k) st) *
          ENNReal.ofReal (K * r ^ k) := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (K * r ^ k) := by
        rw [(closedLoopDist ch (persistentSerialPolicy L vSeq)
          (PMF.pure (φ₀, s₀)) (t - k)).tsum_coe, one_mul]

end NoResetTailBound

section MainSufficiency

private lemma stepTraceMSE_le_of_persistentSerial_unstable {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M L : ℕ} [NeZero N] [NeZero L]
    {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M)) {θ r_geom : ℝ}
    (hθ_nn : 0 ≤ θ) (hθr : θ < r_geom) (hperron : perronRoot (wordProduct ch vSeq) < θ ^ L)
    (p : DiscreteLTI l r) (n : Fin N) (hge : 1 ≤ perronRoot p.matA)
    (hprod_lt : r_geom * perronRoot p.matA ^ 2 < 1) (φ₀ : Fin N → ℕ)
    (hpos₀ : ∀ i, 1 ≤ φ₀ i) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s₀ : S) (t : ℕ),
      stepTraceMSE ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) p n t ≤
        ENNReal.ofReal B := by
  have hr_pos : 0 < r_geom := lt_of_le_of_lt hθ_nn hθr
  let ε : ℝ := (1 / r_geom - perronRoot p.matA ^ 2) / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have h1 : perronRoot p.matA ^ 2 < 1 / r_geom := by
      rw [lt_div_iff₀ hr_pos, mul_comm]
      exact hprod_lt
    linarith
  obtain ⟨κ, hκ_pos, htrace_le⟩ := lemma_c_upper_of_one_le_perronRoot p hge hε_pos
  let q : ℝ := r_geom * (perronRoot p.matA ^ 2 + ε)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    dsimp only [q, ε]
    have : r_geom * (perronRoot p.matA ^ 2 + (1 / r_geom - perronRoot p.matA ^ 2) / 2) =
        (r_geom * perronRoot p.matA ^ 2 + 1) / 2 := by
      field_simp [hr_pos.ne']
      ring
    linarith
  obtain ⟨K_N, hKN_pos, hno_reset⟩ :=
    exists_noReset_tail_bound_of_turnsLeft_le ch vSeq hθ_nn hθr hperron n N
  obtain ⟨K_eq, hKeq_pos, haoi_eq⟩ :=
    exists_aoi_eq_succ_bound ch vSeq hθ_nn hθr hperron n
  let K : ℝ := max K_N K_eq
  have hK_pos : 0 < K := lt_of_lt_of_le hKN_pos (le_max_left _ _)
  let C_init : ℝ := (perronRoot p.matA ^ 2 + ε) ^ (φ₀ n)
  have hC_init_nn : 0 ≤ C_init := by dsimp only [C_init]; positivity
  let B : ℝ := K * κ * C_init + K * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q)
  refine ⟨B, by positivity, fun s₀ t ↦ ?_⟩
  rw [stepTraceMSE_eq_lintegral_dist, lintegral_toMeasure_eq_tsum]
  let μ_t := closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) t
  have hdecomp : ∀ st : (Fin N → ℕ) × S, st ∈ μ_t.support →
      ENNReal.ofReal (traceErr p (st.1 n)) ≤
        (if st.1 n = φ₀ n + t then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (traceErr p (φ₀ n + t)) +
        ∑ k ∈ Finset.range t,
          (if st.1 n = k + 1 then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (traceErr p (k + 1)) := by
    intro st hmem
    have hprop := (mem_support_closedLoopDist_props ch (persistentSerialPolicy L vSeq)
      (φ₀, s₀) n t hmem).1
    rcases hprop with h_no | h_le
    · rw [h_no]
      simp
    · have hst_pos : 1 ≤ st.1 n :=
        (mem_support_closedLoopDist_props ch (persistentSerialPolicy L vSeq)
          (φ₀, s₀) n t hmem).2 hpos₀ n
      have hkm1 : st.1 n - 1 ∈ Finset.range t := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum
        (f := fun k : ℕ ↦
          (if st.1 n = k + 1 then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (traceErr p (k + 1)))
        (fun k _ ↦ zero_le) hkm1
      have hidx : st.1 n - 1 + 1 = st.1 n := by omega
      simp only [hidx, ↓reduceIte, one_mul] at hsingle
      exact hsingle.trans (le_add_of_nonneg_left zero_le)
  have hsum1 :
      (∑' st : (Fin N → ℕ) × S, μ_t st * ENNReal.ofReal (traceErr p (st.1 n))) ≤
      (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = φ₀ n + t then 1 else 0)) *
        ENNReal.ofReal (traceErr p (φ₀ n + t)) +
      ∑ k ∈ Finset.range t,
        (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = k + 1 then 1 else 0)) *
          ENNReal.ofReal (traceErr p (k + 1)) := by
    calc ∑' st : (Fin N → ℕ) × S, μ_t st * ENNReal.ofReal (traceErr p (st.1 n))
        ≤ ∑' st : (Fin N → ℕ) × S, μ_t st *
            ((if st.1 n = φ₀ n + t then (1 : ℝ≥0∞) else 0) *
              ENNReal.ofReal (traceErr p (φ₀ n + t)) +
             ∑ k ∈ Finset.range t,
              (if st.1 n = k + 1 then (1 : ℝ≥0∞) else 0) *
                ENNReal.ofReal (traceErr p (k + 1))) := by
          refine tsum_le_tsum fun st ↦ ?_
          by_cases h0 : μ_t st = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left
              (hdecomp st ((PMF.mem_support_iff _ _).mpr h0)) zero_le
      _ = ∑' st : (Fin N → ℕ) × S,
            (μ_t st * (if st.1 n = φ₀ n + t then 1 else 0) *
              ENNReal.ofReal (traceErr p (φ₀ n + t)) +
             ∑ k ∈ Finset.range t,
              μ_t st * (if st.1 n = k + 1 then 1 else 0) *
                ENNReal.ofReal (traceErr p (k + 1))) := by
          refine tsum_congr fun st ↦ ?_
          rw [mul_add, Finset.mul_sum]
          refine congr_arg₂ (· + ·) (mul_assoc _ _ _).symm ?_
          refine Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
      _ = (∑' st : (Fin N → ℕ) × S,
            μ_t st * (if st.1 n = φ₀ n + t then 1 else 0) *
              ENNReal.ofReal (traceErr p (φ₀ n + t))) +
          ∑' st : (Fin N → ℕ) × S, ∑ k ∈ Finset.range t,
            μ_t st * (if st.1 n = k + 1 then 1 else 0) *
              ENNReal.ofReal (traceErr p (k + 1)) :=
          CompleteLattice.summable.tsum_add CompleteLattice.summable
      _ = (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = φ₀ n + t then 1 else 0)) *
            ENNReal.ofReal (traceErr p (φ₀ n + t)) +
          ∑ k ∈ Finset.range t,
            (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = k + 1 then 1 else 0)) *
              ENNReal.ofReal (traceErr p (k + 1)) := by
          congr 1
          · exact ENNReal.tsum_mul_right
          · rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
            refine Finset.sum_congr rfl fun k _ ↦ ENNReal.tsum_mul_right
  have hprob_no :
      (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = φ₀ n + t then 1 else 0)) ≤
      ENNReal.ofReal (K * r_geom ^ t) := by
    have heq : (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = φ₀ n + t then 1 else 0)) =
        ∫⁻ st', (if st'.1 n = φ₀ n + t then 1 else 0) ∂μ_t.toMeasure := by
      rw [lintegral_toMeasure_eq_tsum]
    rw [heq]
    refine (hno_reset t (φ₀, s₀) hpos₀ (turnsLeft_lt φ₀ n).le).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_left _ _
  have hprob_eq : ∀ k ∈ Finset.range t,
      (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = k + 1 then 1 else 0)) ≤
      ENNReal.ofReal (K * r_geom ^ k) := by
    intro k hk
    have heq : (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = k + 1 then 1 else 0)) =
        ∫⁻ st', (if st'.1 n = k + 1 then 1 else 0) ∂μ_t.toMeasure := by
      rw [lintegral_toMeasure_eq_tsum]
    rw [heq]
    refine (haoi_eq φ₀ hpos₀ s₀ t k (Finset.mem_range.mp hk)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_right _ _
  have hterm_no :
      (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = φ₀ n + t then 1 else 0)) *
        ENNReal.ofReal (traceErr p (φ₀ n + t)) ≤
      ENNReal.ofReal (K * κ * C_init * q ^ t) := by
    have htr_le : ENNReal.ofReal (traceErr p (φ₀ n + t)) ≤
        ENNReal.ofReal (κ * (perronRoot p.matA ^ 2 + ε) ^ (φ₀ n + t)) :=
      ENNReal.ofReal_le_ofReal (htrace_le (φ₀ n + t)).le
    calc (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = φ₀ n + t then 1 else 0)) *
          ENNReal.ofReal (traceErr p (φ₀ n + t))
        ≤ ENNReal.ofReal (K * r_geom ^ t) *
            ENNReal.ofReal (κ * (perronRoot p.matA ^ 2 + ε) ^ (φ₀ n + t)) :=
          mul_le_mul' hprob_no htr_le
      _ = ENNReal.ofReal ((K * r_geom ^ t) * (κ * (perronRoot p.matA ^ 2 + ε) ^ (φ₀ n + t))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (K * κ * C_init * q ^ t) := by
          dsimp only [q, C_init]
          rw [pow_add, mul_pow]
          ring_nf
  have hterm_sum :
      (∑ k ∈ Finset.range t,
        (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = k + 1 then 1 else 0)) *
          ENNReal.ofReal (traceErr p (k + 1))) ≤
      ENNReal.ofReal (K * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q)) := by
    have hgeom_sum : ∑ k ∈ Finset.range t, K * κ * (perronRoot p.matA ^ 2 + ε) * q ^ k ≤
        K * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q) := by
      rw [← Finset.mul_sum, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [geom_sum_eq hq_lt.ne]
      have hsub : 1 - q ^ t ≤ 1 := sub_le_self 1 (pow_nonneg hq_nn t)
      have hdenom : 0 < 1 - q := sub_pos.mpr hq_lt
      have hneg : (q ^ t - 1) / (q - 1) = (1 - q ^ t) / (1 - q) := by
        rw [← neg_sub 1 (q ^ t), ← neg_sub 1 q, neg_div_neg_eq]
      rw [hneg, ← one_div]
      exact div_le_div_of_nonneg_right hsub hdenom.le
    calc (∑ k ∈ Finset.range t,
            (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = k + 1 then 1 else 0)) *
              ENNReal.ofReal (traceErr p (k + 1)))
        ≤ ∑ k ∈ Finset.range t,
            ENNReal.ofReal (K * r_geom ^ k) *
              ENNReal.ofReal (κ * (perronRoot p.matA ^ 2 + ε) ^ (k + 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact mul_le_mul' (hprob_eq k hk) (ENNReal.ofReal_le_ofReal (htrace_le (k + 1)).le)
      _ = ∑ k ∈ Finset.range t,
            ENNReal.ofReal (K * κ * (perronRoot p.matA ^ 2 + ε) * q ^ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [q]
          rw [pow_succ, mul_pow]
          ring
      _ = ENNReal.ofReal (∑ k ∈ Finset.range t, K * κ * (perronRoot p.matA ^ 2 + ε) * q ^ k) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity).symm
      _ ≤ ENNReal.ofReal (K * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q)) :=
          ENNReal.ofReal_le_ofReal hgeom_sum
  have hqt_le_one : q ^ t ≤ 1 := pow_le_one₀ hq_nn hq_lt.le
  have hcoeff_nn : 0 ≤ K * κ * C_init := by positivity
  calc (∑' st : (Fin N → ℕ) × S, μ_t st * ENNReal.ofReal (traceErr p (st.1 n)))
      ≤ ENNReal.ofReal (K * κ * C_init * q ^ t) +
          ENNReal.ofReal (K * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q)) :=
        hsum1.trans (add_le_add hterm_no hterm_sum)
    _ = ENNReal.ofReal (K * κ * C_init * q ^ t + K * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal B := by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [B]
        nlinarith

private lemma stepTraceMSE_le_of_perronRoot_lt_one {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (p : DiscreteLTI l r) (n : Fin N) (hlt : perronRoot p.matA < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℕ, stepTraceMSE ch π μ₀ p n t ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB_nn, hB⟩ := traceErr_uniform_bound_of_perronRoot_lt_one p hlt
  refine ⟨B, hB_nn, fun t ↦ ?_⟩
  rw [stepTraceMSE_eq_lintegral_dist, lintegral_toMeasure_eq_tsum]
  calc ∑' st : (Fin N → ℕ) × S,
        closedLoopDist ch π μ₀ t st * ENNReal.ofReal (traceErr p (st.1 n))
      ≤ ∑' st : (Fin N → ℕ) × S, closedLoopDist ch π μ₀ t st * ENNReal.ofReal B := by
        refine tsum_le_tsum fun st ↦ ?_
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hB (st.1 n))) zero_le
    _ = (∑' st : (Fin N → ℕ) × S, closedLoopDist ch π μ₀ t st) * ENNReal.ofReal B :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal B := by rw [(closedLoopDist ch π μ₀ t).tsum_coe, one_mul]

/-- **Sufficiency of Theorem 1 (`\ref{theo:main}`)**: if $\rho_{\max}^2 \lambda_\infty < 1$,
then there exists a finite-block persistent serial scheduling policy stabilizing all $N$ remote
estimation loops in average mean-square error from every valid initial AoI and channel state. -/
theorem theorem_1_sufficiency {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} [NeZero N] [NeZero M] {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (hsuf : rhoMax proc ^ 2 * lambdaInf ch < 1) :
    IsStabilizable ch proc := by
  rw [isStabilizable_iff]
  by_cases hρ_lt : rhoMax proc < 1
  · obtain ⟨v₀⟩ : Nonempty (Fin 1 → (S → Fin M)) := inferInstance
    refine ⟨persistentSerialPolicy 1 v₀, fun φ₀ _ s₀ ↦ ?_⟩
    rw [isStableUnder_iff]
    refine ENNReal.sum_lt_top.mpr fun n _ ↦ ?_
    have hn_lt : perronRoot (proc n).matA < 1 := (perronRoot_le_rhoMax proc n).trans_lt hρ_lt
    obtain ⟨B, _, hB⟩ := stepTraceMSE_le_of_perronRoot_lt_one ch (persistentSerialPolicy 1 v₀)
      (PMF.pure (φ₀, s₀)) (proc n) n hn_lt
    have havg : avgMSE ch (persistentSerialPolicy 1 v₀) (PMF.pure (φ₀, s₀)) (proc n) n ≤
        ENNReal.ofReal B :=
      avgMSE_le_of_stepTraceMSE_le ch (persistentSerialPolicy 1 v₀) (PMF.pure (φ₀, s₀))
        (proc n) n B 0 (fun _ ht ↦ absurd ht (Nat.not_lt_zero _)) (fun t _ ↦ hB t)
    exact lt_of_le_of_lt havg ENNReal.ofReal_lt_top
  · have hρ_ge : 1 ≤ rhoMax proc := not_lt.mp hρ_lt
    have hρ2_pos : 0 < rhoMax proc ^ 2 := by positivity
    have hlam_lt_inv : lambdaInf ch < 1 / rhoMax proc ^ 2 := by
      rw [lt_div_iff₀ hρ2_pos, mul_comm]
      exact hsuf
    let θ : ℝ := (lambdaInf ch + 1 / rhoMax proc ^ 2) / 2
    let r_geom : ℝ := (θ + 1 / rhoMax proc ^ 2) / 2
    have hθ_gt_lam : lambdaInf ch < θ := by dsimp only [θ]; linarith
    have hθ_nn : 0 ≤ θ := (lambdaInf_nonneg ch).trans hθ_gt_lam.le
    have hθr : θ < r_geom := by dsimp only [θ, r_geom]; linarith
    have hr_lt_inv : r_geom < 1 / rhoMax proc ^ 2 := by dsimp only [θ, r_geom]; linarith
    have hr_prod_lt : r_geom * rhoMax proc ^ 2 < 1 := by
      have h1 := (lt_div_iff₀ hρ2_pos).mp hr_lt_inv
      linarith
    obtain ⟨L, hL_ge, vSeq, hperron⟩ := exists_lambdaL_lt_of_lambdaInf_lt ch hθ_gt_lam
    have _ : NeZero L := ⟨by omega⟩
    let π : Policy N M S := persistentSerialPolicy L vSeq
    refine ⟨π, fun φ₀ hpos₀ s₀ ↦ ?_⟩
    rw [isStableUnder_iff]
    refine ENNReal.sum_lt_top.mpr fun n _ ↦ ?_
    by_cases hn_lt : perronRoot (proc n).matA < 1
    · obtain ⟨B, _, hB⟩ := stepTraceMSE_le_of_perronRoot_lt_one ch π (PMF.pure (φ₀, s₀))
        (proc n) n hn_lt
      have havg : avgMSE ch π (PMF.pure (φ₀, s₀)) (proc n) n ≤ ENNReal.ofReal B :=
        avgMSE_le_of_stepTraceMSE_le ch π (PMF.pure (φ₀, s₀)) (proc n) n B 0
          (fun _ ht ↦ absurd ht (Nat.not_lt_zero _)) (fun t _ ↦ hB t)
      exact lt_of_le_of_lt havg ENNReal.ofReal_lt_top
    · have hn_ge : 1 ≤ perronRoot (proc n).matA := not_lt.mp hn_lt
      have hn_le_max : perronRoot (proc n).matA ≤ rhoMax proc := perronRoot_le_rhoMax proc n
      have hprod_n : r_geom * perronRoot (proc n).matA ^ 2 < 1 := by
        have hsq_le : perronRoot (proc n).matA ^ 2 ≤ rhoMax proc ^ 2 := by nlinarith
        have hr_nn : 0 ≤ r_geom := hθ_nn.trans hθr.le
        nlinarith
      obtain ⟨B, _, hB⟩ := stepTraceMSE_le_of_persistentSerial_unstable ch vSeq hθ_nn hθr
        hperron (proc n) n hn_ge hprod_n φ₀ hpos₀
      have havg : avgMSE ch π (PMF.pure (φ₀, s₀)) (proc n) n ≤ ENNReal.ofReal B :=
        avgMSE_le_of_stepTraceMSE_le ch π (PMF.pure (φ₀, s₀)) (proc n) n B 0
          (fun _ ht ↦ absurd ht (Nat.not_lt_zero _)) (fun t _ ↦ hB s₀ t)
      exact lt_of_le_of_lt havg ENNReal.ofReal_lt_top

end MainSufficiency

end Papers.arxiv_2104_04181
