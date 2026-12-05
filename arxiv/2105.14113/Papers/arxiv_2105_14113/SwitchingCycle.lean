module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiming Xiang, "Necessary and Sufficient
   Conditions for Stability of Discrete-Time Switched Linear Systems with Ranged Dwell Time",
   arXiv:2105.14113 (v1), https://arxiv.org/abs/2105.14113. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2105_14113.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# $L$-Switching-Cycles and Trajectory Concatenation Bridges

Formalizes Definition 2 ($L$-switching-cycle) from Weiming Xiang (`arXiv:2105.14113v1`),
proves the exact combinatorial count $M = N(N-1)^{L-1}d^L$, and establishes the correspondence
between blocks of ranged dwell-time switching signals and $L$-switching-cycles.

## Main declarations

- `LSwitchingCycle`: an $L$-switching-cycle $(\mathcal{L}_h, \Gamma_h)$ with adjacent distinct
  modes $i_{h,\ell} \neq i_{h,\ell+1}$ and dwell times
  $\tau_{h,\ell} \in [\tau_{\min}, \tau_{\max}]$.
- `card_lSwitchingCycle`: exact count $N(N-1)^{L-1}(\tau_{\max} - \tau_{\min} + 1)^L$.
- `LSwitchingCycle.totalTime`, `LSwitchingCycle.prefixTime`, `LSwitchingCycle.modeAt`,
  `LSwitchingCycle.transitionMatrix`: total duration $T_h$, stage-prefix times, local active
  mode, and state transition matrix $\Phi_h$.
- `exists_cycle_of_rangedDwell_block`, `exists_rangedDwell_starting_with_cycle`: bidirectional
  bridge between switching signals in $\mathcal{D}_{[\tau_{\min}, \tau_{\max}]}$ and
  $L$-switching-cycles.

## Source correspondence

- Definition 2 ($L$-switching-cycle): `main.tex` lines 170–178 (`def2`).
- State transition matrix $\Phi_h$: `main.tex` lines 204–205 (`eq:thm1_3`), 351–359 (`eq:pthm1_24`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14113

open Matrix

section LSwitchingCycle

variable {nx N L τ_min τ_max : ℕ}

/-- Definition 2: An $L$-switching-cycle $(\mathcal{L}_h, \Gamma_h)$ consists of a sequence of
$L$ modes $i_{h,1}, \ldots, i_{h,L} \in \mathrm{Fin}\,N$ with $i_{h,\ell} \neq i_{h,\ell+1}$
and a sequence of $L$ activation durations $\tau_{h,1}, \ldots, \tau_{h,L} \in
[\tau_{\min}, \tau_{\max}]$. -/
@[ext]
structure LSwitchingCycle (N L τ_min τ_max : ℕ) where
  /-- Subsystem mode indices $(i_{h,1}, \ldots, i_{h,L})$. -/
  modes : Fin L → Fin N
  /-- Dwell times $(\tau_{h,1}, \ldots, \tau_{h,L})$ in each stage. -/
  dwells : Fin L → ℕ
  /-- Adjacent modes in an $L$-switching-cycle are distinct ($i_{h,\ell} \neq i_{h,\ell+1}$). -/
  modes_adj_ne : ∀ (ℓ : ℕ) (hℓ : ℓ + 1 < L), modes ⟨ℓ, by omega⟩ ≠ modes ⟨ℓ + 1, hℓ⟩
  /-- Each dwell time is at least $\tau_{\min}$. -/
  dwells_ge : ∀ ℓ : Fin L, τ_min ≤ dwells ℓ
  /-- Each dwell time is at most $\tau_{\max}$. -/
  dwells_le : ∀ ℓ : Fin L, dwells ℓ ≤ τ_max

/-- Sequence of $L$ modes in $\mathrm{Fin}\,N$ with adjacent entries distinct. -/
@[ext]
private structure AdjDistinctSeq (N L : ℕ) where
  seq : Fin L → Fin N
  adj_ne : ∀ (ℓ : ℕ) (hℓ : ℓ + 1 < L), seq ⟨ℓ, by omega⟩ ≠ seq ⟨ℓ + 1, hℓ⟩

private def adjDistinctSubEquiv (N L : ℕ) :
    AdjDistinctSeq N L ≃
      { f : Fin L → Fin N // ∀ (ℓ : Fin L) (hℓ : ℓ.1 + 1 < L), f ℓ ≠ f ⟨ℓ.1 + 1, hℓ⟩ } where
  toFun s := ⟨s.seq, fun ℓ hℓ ↦ s.adj_ne ℓ.1 hℓ⟩
  invFun p := ⟨p.1, fun ℓ hℓ ↦ p.2 ⟨ℓ, by omega⟩ hℓ⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (N L : ℕ) : Fintype (AdjDistinctSeq N L) :=
  Fintype.ofEquiv _ (adjDistinctSubEquiv N L).symm

/-- Equivalence between `LSwitchingCycle N L τ_min τ_max` and
`AdjDistinctSeq N L × (Fin L → Finset.Icc τ_min τ_max)`. -/
private def cycleProductEquiv (N L τ_min τ_max : ℕ) :
    LSwitchingCycle N L τ_min τ_max ≃
      AdjDistinctSeq N L × (Fin L → Finset.Icc τ_min τ_max) where
  toFun h :=
    (⟨h.modes, h.modes_adj_ne⟩,
      fun ℓ ↦ ⟨h.dwells ℓ, Finset.mem_Icc.mpr ⟨h.dwells_ge ℓ, h.dwells_le ℓ⟩⟩)
  invFun p :=
    { modes := p.1.seq
      dwells := fun ℓ ↦ (p.2 ℓ).1
      modes_adj_ne := p.1.adj_ne
      dwells_ge := fun ℓ ↦ (Finset.mem_Icc.mp (p.2 ℓ).2).1
      dwells_le := fun ℓ ↦ (Finset.mem_Icc.mp (p.2 ℓ).2).2 }
  left_inv _ := rfl
  right_inv _ := rfl

instance (N L τ_min τ_max : ℕ) : DecidableEq (LSwitchingCycle N L τ_min τ_max) :=
  fun a b ↦
    if h1 : a.modes = b.modes then
      if h2 : a.dwells = b.dwells then
        isTrue (LSwitchingCycle.ext h1 h2)
      else
        isFalse (fun h ↦ h2 (congrArg LSwitchingCycle.dwells h))
    else
      isFalse (fun h ↦ h1 (congrArg LSwitchingCycle.modes h))

noncomputable instance (N L τ_min τ_max : ℕ) : Fintype (LSwitchingCycle N L τ_min τ_max) :=
  Fintype.ofInjective
    (fun h : LSwitchingCycle N L τ_min τ_max ↦
      (h.modes, fun ℓ ↦ (⟨h.dwells ℓ, Finset.mem_Icc.mpr ⟨h.dwells_ge ℓ, h.dwells_le ℓ⟩⟩ :
        Finset.Icc τ_min τ_max)))
    (fun a b hab ↦ by
      have hm : a.modes = b.modes := congrArg Prod.fst hab
      have hd : a.dwells = b.dwells := by
        ext ℓ
        exact congrArg Subtype.val (congrFun (congrArg Prod.snd hab) ℓ)
      exact LSwitchingCycle.ext hm hd)

private def adjDistinctOneEquiv (N : ℕ) : AdjDistinctSeq N 1 ≃ Fin N where
  toFun s := s.seq ⟨0, Nat.zero_lt_one⟩
  invFun x := ⟨fun _ ↦ x, fun ℓ hℓ ↦ by omega⟩
  left_inv s := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl

private def adjDistinctSuccEquiv (N k : ℕ) (hk : 1 ≤ k) :
    AdjDistinctSeq N (k + 1) ≃
      Σ prev : AdjDistinctSeq N k, { x : Fin N // x ≠ prev.seq ⟨k - 1, by omega⟩ } where
  toFun s :=
    ⟨⟨fun i ↦ s.seq i.castSucc, fun ℓ hℓ ↦ s.adj_ne ℓ (Nat.lt_succ_of_lt hℓ)⟩,
      ⟨s.seq (Fin.last k), fun heq ↦ s.adj_ne (k - 1) (by omega) (by
        have h1 : (⟨k - 1, by omega⟩ : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).castSucc := rfl
        have h2 : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp; omega
        rw [h1, h2]
        exact heq.symm)⟩⟩
  invFun p :=
    ⟨Fin.snoc p.1.seq p.2.1, by
      intro ℓ hℓ
      by_cases hlt : ℓ + 1 < k
      · have h1 : (⟨ℓ, by omega⟩ : Fin (k + 1)) = (⟨ℓ, by omega⟩ : Fin k).castSucc := rfl
        have h2 : (⟨ℓ + 1, hℓ⟩ : Fin (k + 1)) = (⟨ℓ + 1, hlt⟩ : Fin k).castSucc := rfl
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact p.1.adj_ne ℓ hlt
      · have heq : ℓ = k - 1 := by omega
        subst heq
        have h1 : (⟨k - 1, by omega⟩ : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).castSucc := rfl
        have h2 : (⟨k - 1 + 1, hℓ⟩ : Fin (k + 1)) = Fin.last k := by ext; simp; omega
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
        exact p.2.2.symm⟩
  left_inv s := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv
    | ⟨prev, tail⟩ => by
      refine Sigma.ext ?_ ?_
      · ext i; simp
      · exact (Subtype.heq_iff_coe_eq (fun _ ↦ by
          dsimp only
          rw [Fin.snoc_castSucc])).mpr (by dsimp only; simp)

private theorem card_adjDistinctSeq (N L : ℕ) (hL : 1 ≤ L) :
    Fintype.card (AdjDistinctSeq N L) = N * (N - 1) ^ (L - 1) := by
  induction L with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      rw [Fintype.card_congr (adjDistinctOneEquiv N), Fintype.card_fin]
      simp
    · have hk1 : 1 ≤ k := by omega
      rw [Fintype.card_congr (adjDistinctSuccEquiv N k hk1), Fintype.card_sigma]
      have hfib : ∀ prev : AdjDistinctSeq N k,
          Fintype.card { x : Fin N // x ≠ prev.seq ⟨k - 1, by omega⟩ } = N - 1 := by
        intro prev
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ih hk1]
      have hexp : k - 1 + 1 = k := by omega
      calc
        N * (N - 1) ^ (k - 1) * (N - 1) = N * ((N - 1) ^ (k - 1) * (N - 1)) := by ring
        _ = N * (N - 1) ^ (k - 1 + 1) := by rw [pow_succ]
        _ = N * (N - 1) ^ k := by rw [hexp]

/-- Exact cardinality formula $M = N(N-1)^{L-1}d^L$ (with $d = \tau_{\max} - \tau_{\min} + 1$)
from Definition 2. -/
theorem card_lSwitchingCycle (N L τ_min τ_max : ℕ) (hL : 1 ≤ L) (hτ : τ_min ≤ τ_max) :
    Fintype.card (LSwitchingCycle N L τ_min τ_max) =
      N * (N - 1) ^ (L - 1) * (τ_max - τ_min + 1) ^ L := by
  rw [Fintype.card_congr (cycleProductEquiv N L τ_min τ_max), Fintype.card_prod,
    card_adjDistinctSeq N L hL, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Nat.card_Icc]
  have hsub : τ_max + 1 - τ_min = τ_max - τ_min + 1 := by omega
  rw [hsub]

/-- When $N \ge 2$ and $\tau_{\min} \le \tau_{\max}$, `LSwitchingCycle N L τ_min τ_max`
is nonempty for every $L$. -/
theorem nonempty_lSwitchingCycle_of_two_le (hN : 2 ≤ N) (hτ : τ_min ≤ τ_max) :
    Nonempty (LSwitchingCycle N L τ_min τ_max) := by
  refine ⟨⟨fun ℓ ↦ ⟨ℓ.1 % 2, Nat.lt_of_lt_of_le (Nat.mod_lt ℓ.1 (by norm_num)) hN⟩,
    fun _ ↦ τ_min, fun ℓ hℓ heq ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ hτ⟩⟩
  have hval := congrArg Fin.val heq
  dsimp at hval
  omega

/-- For $L = 1$, `LSwitchingCycle N 1 τ_min τ_max` is nonempty whenever $1 \le N$ and
$\tau_{\min} \le \tau_{\max}$. -/
theorem nonempty_lSwitchingCycle_one (hN : 1 ≤ N) (hτ : τ_min ≤ τ_max) :
    Nonempty (LSwitchingCycle N 1 τ_min τ_max) :=
  ⟨⟨fun _ ↦ ⟨0, hN⟩, fun _ ↦ τ_min, fun _ hℓ ↦ by omega, fun _ ↦ le_rfl, fun _ ↦ hτ⟩⟩

/-- Total activation duration $T_h = \sum_{\ell=1}^L \tau_{h,\ell}$ of an $L$-switching-cycle. -/
def LSwitchingCycle.totalTime (h : LSwitchingCycle N L τ_min τ_max) : ℕ :=
  ∑ ℓ : Fin L, h.dwells ℓ

theorem LSwitchingCycle.totalTime_def (h : LSwitchingCycle N L τ_min τ_max) :
    h.totalTime = ∑ ℓ : Fin L, h.dwells ℓ := by
  unfold LSwitchingCycle.totalTime
  rfl

/-- Lower bound $L \tau_{\min} \le T_h$ on the total activation duration of an
$L$-switching-cycle. -/
theorem LSwitchingCycle.mul_dwell_le_totalTime (h : LSwitchingCycle N L τ_min τ_max) :
    L * τ_min ≤ h.totalTime := by
  calc
    L * τ_min = ∑ _ℓ : Fin L, τ_min := by simp
    _ ≤ ∑ ℓ : Fin L, h.dwells ℓ := Finset.sum_le_sum fun ℓ _ ↦ h.dwells_ge ℓ

/-- If $1 \le L$ and $1 \le \tau_{\min}$, then $1 \le T_h$. -/
theorem LSwitchingCycle.one_le_totalTime (h : LSwitchingCycle N L τ_min τ_max)
    (hL : 1 ≤ L) (hτ : 1 ≤ τ_min) : 1 ≤ h.totalTime := by
  calc
    1 = 1 * 1 := by ring
    _ ≤ L * τ_min := Nat.mul_le_mul hL hτ
    _ ≤ h.totalTime := h.mul_dwell_le_totalTime

/-- Cumulative activation time $\sum_{r < \ell} \tau_{h,r}$ prior to stage $\ell$. -/
def LSwitchingCycle.prefixTime (h : LSwitchingCycle N L τ_min τ_max) (ℓ : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.1 < ℓ), h.dwells i

@[simp]
theorem LSwitchingCycle.prefixTime_zero (h : LSwitchingCycle N L τ_min τ_max) :
    h.prefixTime 0 = 0 := by
  simp [LSwitchingCycle.prefixTime]

theorem LSwitchingCycle.prefixTime_succ (h : LSwitchingCycle N L τ_min τ_max) (ℓ : Fin L) :
    h.prefixTime (ℓ.1 + 1) = h.prefixTime ℓ.1 + h.dwells ℓ := by
  unfold LSwitchingCycle.prefixTime
  have hset : Finset.univ.filter (fun i : Fin L ↦ i.1 < ℓ.1 + 1) =
      insert ℓ (Finset.univ.filter (fun i : Fin L ↦ i.1 < ℓ.1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : ℓ ∉ Finset.univ.filter (fun i : Fin L ↦ i.1 < ℓ.1) := by simp
  rw [hset, Finset.sum_insert hnotmem, Nat.add_comm]

theorem LSwitchingCycle.prefixTime_eq_totalTime (h : LSwitchingCycle N L τ_min τ_max) :
    h.prefixTime L = h.totalTime := by
  unfold LSwitchingCycle.prefixTime LSwitchingCycle.totalTime
  have hset : Finset.univ.filter (fun i : Fin L ↦ i.1 < L) = Finset.univ := by
    ext i
    simp
  rw [hset]

theorem LSwitchingCycle.prefixTime_mono (h : LSwitchingCycle N L τ_min τ_max)
    {a b : ℕ} (hab : a ≤ b) :
    h.prefixTime a ≤ h.prefixTime b := by
  unfold LSwitchingCycle.prefixTime
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- Every local time $k < T_h$ lies in a unique stage $\ell \in \mathrm{Fin}\,L$ with
`prefixTime ℓ ≤ k < prefixTime (ℓ + 1)`. -/
theorem LSwitchingCycle.exists_stage_of_lt_totalTime (h : LSwitchingCycle N L τ_min τ_max)
    {k : ℕ} (hk : k < h.totalTime) :
    ∃ ℓ : Fin L, h.prefixTime ℓ.1 ≤ k ∧ k < h.prefixTime (ℓ.1 + 1) := by
  classical
  have hex : ∃ m : ℕ, m ≤ L ∧ k < h.prefixTime m :=
    ⟨L, le_rfl, h.prefixTime_eq_totalTime.symm ▸ hk⟩
  have hm_spec : Nat.find hex ≤ L ∧ k < h.prefixTime (Nat.find hex) := Nat.find_spec hex
  cases hm : Nat.find hex with
  | zero =>
    rw [hm, h.prefixTime_zero] at hm_spec
    exact absurd hm_spec.2 (Nat.not_lt_zero k)
  | succ r =>
    rw [hm] at hm_spec
    have hrL : r < L := by omega
    refine ⟨⟨r, hrL⟩, ?_, hm_spec.2⟩
    by_contra hlt
    push Not at hlt
    have hlt_find : r < Nat.find hex := by
      rw [hm]
      exact Nat.lt_succ_self r
    exact Nat.find_min hex hlt_find ⟨by omega, hlt⟩

/-- Active subsystem mode at local time $k \in \{0, \ldots, T_h - 1\}$ within cycle $h$. -/
noncomputable def LSwitchingCycle.modeAt (h : LSwitchingCycle N L τ_min τ_max)
    (hN : 0 < N) (k : ℕ) : Fin N :=
  if hk : ∃ ℓ : Fin L, h.prefixTime ℓ.1 ≤ k ∧ k < h.prefixTime (ℓ.1 + 1) then
    h.modes (Classical.choose hk)
  else
    ⟨0, hN⟩

theorem LSwitchingCycle.modeAt_of_mem_stage (h : LSwitchingCycle N L τ_min τ_max)
    (hN : 0 < N) {k : ℕ} (ℓ : Fin L) (hlo : h.prefixTime ℓ.1 ≤ k)
    (hhi : k < h.prefixTime (ℓ.1 + 1)) :
    h.modeAt hN k = h.modes ℓ := by
  have hex : ∃ ℓ' : Fin L, h.prefixTime ℓ'.1 ≤ k ∧ k < h.prefixTime (ℓ'.1 + 1) := ⟨ℓ, hlo, hhi⟩
  unfold LSwitchingCycle.modeAt
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = ℓ := by
    ext
    by_contra hne
    rcases lt_trichotomy (Classical.choose hex).1 ℓ.1 with hlt | heq' | hgt
    · have hle : h.prefixTime ((Classical.choose hex).1 + 1) ≤ h.prefixTime ℓ.1 :=
        h.prefixTime_mono (by omega)
      omega
    · exact hne heq'
    · have hle : h.prefixTime (ℓ.1 + 1) ≤ h.prefixTime (Classical.choose hex).1 :=
        h.prefixTime_mono (by omega)
      omega
  rw [heq]

/-- State transition matrix $\Phi_h = \prod_{\ell=0}^{L-1} A_{i_{h, L-\ell}}^{\tau_{h, L-\ell}}$
over the $L$-switching-cycle $h$. -/
def LSwitchingCycle.transitionMatrix (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (h : LSwitchingCycle N L τ_min τ_max) : Matrix (Fin nx) (Fin nx) ℝ :=
  Fin.foldl L (fun acc ℓ ↦ (A (h.modes ℓ)) ^ (h.dwells ℓ) * acc) 1

/-- Prefix sub-cycle of length `m ≤ L` obtained by restricting `h` to the first `m` stages. -/
private def takePrefix (h : LSwitchingCycle N L τ_min τ_max)
    (m : ℕ) (hm : m ≤ L) : LSwitchingCycle N m τ_min τ_max where
  modes i := h.modes ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
  dwells i := h.dwells ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
  modes_adj_ne ℓ hℓ := h.modes_adj_ne ℓ (Nat.lt_of_lt_of_le hℓ hm)
  dwells_ge i := h.dwells_ge ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
  dwells_le i := h.dwells_le ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩

private theorem takePrefix_transitionMatrix
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (h : LSwitchingCycle N L τ_min τ_max)
    (m : ℕ) (hm : m < L) :
    (takePrefix h (m + 1) (Nat.succ_le_of_lt hm)).transitionMatrix A =
      (A (h.modes ⟨m, hm⟩)) ^ (h.dwells ⟨m, hm⟩) * (takePrefix h m hm.le).transitionMatrix A := by
  unfold LSwitchingCycle.transitionMatrix takePrefix
  rw [Fin.foldl_succ_last]
  rfl

/-- Executing a switching signal matching `h.modeAt` for `h.totalTime` steps transforms
the state by `h.transitionMatrix A`. -/
theorem LSwitchingCycle.trajectory_eq_stepVec_transitionMatrix
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (h : LSwitchingCycle N L τ_min τ_max)
    (hN : 0 < N) (σ : ℕ → Fin N) (x₀ : EuclideanSpace ℝ (Fin nx)) (a : ℕ)
    (hmatch : ∀ k : ℕ, k < h.totalTime → σ (a + k) = h.modeAt hN k) :
    switchedTrajectory A σ x₀ (a + h.totalTime) =
      stepVec (h.transitionMatrix A) (switchedTrajectory A σ x₀ a) := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ L),
      switchedTrajectory A σ x₀ (a + h.prefixTime m) =
        stepVec ((takePrefix h m hm).transitionMatrix A) (switchedTrajectory A σ x₀ a) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [LSwitchingCycle.transitionMatrix]
    | succ r ih =>
      intro hr
      have hr_lt : r < L := Nat.lt_of_succ_le hr
      let idx : Fin L := ⟨r, hr_lt⟩
      have hsucc_eq : h.prefixTime (r + 1) = h.prefixTime r + h.dwells idx :=
        h.prefixTime_succ idx
      rw [hsucc_eq, ← Nat.add_assoc,
        switchedTrajectory_const_interval A σ x₀ (a + h.prefixTime r) (h.dwells idx) (h.modes idx),
        ih hr_lt.le, ← stepVec_mul, ← takePrefix_transitionMatrix A h r hr_lt]
      intro t ht
      rw [Nat.add_assoc, hmatch (h.prefixTime r + t) ?_]
      · exact h.modeAt_of_mem_stage hN idx (Nat.le_add_right _ _)
          (by rw [hsucc_eq]; omega)
      · calc
          h.prefixTime r + t < h.prefixTime (r + 1) := by rw [hsucc_eq]; omega
          _ ≤ h.prefixTime L := h.prefixTime_mono hr
          _ = h.totalTime := h.prefixTime_eq_totalTime
  rw [← h.prefixTime_eq_totalTime]
  simpa [takePrefix] using hprefix L le_rfl

/-- Given any switching signal $\sigma \in \mathcal{D}_{[\tau_{\min}, \tau_{\max}]}$ with
switching instants $\{k_n\}$ and modes $\{m_n\}$, every $L$-block $[k_{nL}, k_{(n+1)L})$
induces an `LSwitchingCycle N L τ_min τ_max` whose trajectory matches $\sigma$. -/
theorem exists_cycle_of_rangedDwell_block
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (hN : 0 < N) {τ_min τ_max : ℕ}
    (hτ1 : 1 ≤ τ_min)
    {k : ℕ → ℕ} {m : ℕ → Fin N} {σ : ℕ → Fin N}
    (hstep : ∀ r : ℕ, τ_min ≤ k (r + 1) - k r ∧ k (r + 1) - k r ≤ τ_max)
    (hadj : ∀ r : ℕ, m r ≠ m (r + 1))
    (hsig : ∀ r t : ℕ, k r ≤ t → t < k (r + 1) → σ t = m r)
    (n : ℕ) :
    ∃ h : LSwitchingCycle N L τ_min τ_max,
      k ((n + 1) * L) = k (n * L) + h.totalTime ∧
      (∀ t : ℕ, t < h.totalTime → σ (k (n * L) + t) = h.modeAt hN t) ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin nx),
        switchedTrajectory A σ x₀ (k ((n + 1) * L)) =
          stepVec (h.transitionMatrix A) (switchedTrajectory A σ x₀ (k (n * L))) := by
  let h : LSwitchingCycle N L τ_min τ_max :=
    { modes := fun ℓ ↦ m (n * L + ℓ.1)
      dwells := fun ℓ ↦ k (n * L + ℓ.1 + 1) - k (n * L + ℓ.1)
      modes_adj_ne := fun ℓ hℓ ↦ by
        simpa [Nat.add_assoc] using hadj (n * L + ℓ)
      dwells_ge := fun ℓ ↦ (hstep (n * L + ℓ.1)).1
      dwells_le := fun ℓ ↦ (hstep (n * L + ℓ.1)).2 }
  have hprefix_eq : ∀ r : ℕ, r ≤ L → k (n * L + r) = k (n * L) + h.prefixTime r := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hr_lt : r < L := Nat.lt_of_succ_le hr
      let idx : Fin L := ⟨r, hr_lt⟩
      have hsucc_eq : h.prefixTime (r + 1) = h.prefixTime r + h.dwells idx :=
        h.prefixTime_succ idx
      have hind := ih hr_lt.le
      have hstep_pos : 1 ≤ k (n * L + r + 1) - k (n * L + r) :=
        hτ1.trans (hstep (n * L + r)).1
      have hle : k (n * L + r) ≤ k (n * L + r + 1) := by omega
      have hdwell_eq : k (n * L + r + 1) = k (n * L + r) + h.dwells idx := by
        dsimp [h, idx]
        exact (Nat.add_sub_of_le hle).symm
      calc
        k (n * L + r + 1) = k (n * L + r) + h.dwells idx := hdwell_eq
        _ = (k (n * L) + h.prefixTime r) + h.dwells idx := by rw [hind]
        _ = k (n * L) + (h.prefixTime r + h.dwells idx) := Nat.add_assoc _ _ _
        _ = k (n * L) + h.prefixTime (r + 1) := by rw [← hsucc_eq]
  have hend : k ((n + 1) * L) = k (n * L) + h.totalTime := by
    have hmul : (n + 1) * L = n * L + L := by ring
    rw [hmul, ← h.prefixTime_eq_totalTime]
    exact hprefix_eq L le_rfl
  have hmatch_all : ∀ t : ℕ, t < h.totalTime → σ (k (n * L) + t) = h.modeAt hN t := by
    intro t ht
    obtain ⟨ℓ, hlo, hhi⟩ := h.exists_stage_of_lt_totalTime ht
    have hlo' : k (n * L + ℓ.1) ≤ k (n * L) + t := by
      rw [hprefix_eq ℓ.1 ℓ.2.le]
      omega
    have hhi' : k (n * L) + t < k (n * L + ℓ.1 + 1) := by
      have hsucc : k (n * L + ℓ.1 + 1) = k (n * L) + h.prefixTime (ℓ.1 + 1) :=
        hprefix_eq (ℓ.1 + 1) ℓ.2
      rw [hsucc]
      omega
    rw [hsig (n * L + ℓ.1) (k (n * L) + t) hlo' hhi', h.modeAt_of_mem_stage hN ℓ hlo hhi]
  refine ⟨h, hend, hmatch_all, fun x₀ ↦ ?_⟩
  rw [hend]
  exact h.trajectory_eq_stepVec_transitionMatrix A hN σ x₀ (k (n * L)) hmatch_all

/-- Given $N \ge 2$, $1 \le L$, $1 \le \tau_{\min} \le \tau_{\max}$, and any $L$-switching-cycle
$h$, there exists a switching signal $\sigma \in \mathcal{D}_{[\tau_{\min}, \tau_{\max}]}$ that
executes $h$ on $[0, T_h)$, hence satisfies $x(T_h) = \Phi_h x(0)$. -/
theorem exists_rangedDwell_starting_with_cycle
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (hN : 2 ≤ N) (hL : 1 ≤ L) (hτ1 : 1 ≤ τ_min) (hτ2 : τ_min ≤ τ_max)
    (h : LSwitchingCycle N L τ_min τ_max) :
    ∃ σ ∈ rangedDwellSet N τ_min τ_max,
      ∀ x₀ : EuclideanSpace ℝ (Fin nx),
        switchedTrajectory A σ x₀ h.totalTime = stepVec (h.transitionMatrix A) x₀ := by
  let lastIdx : Fin L := ⟨L - 1, by omega⟩
  let lastMode : Fin N := h.modes lastIdx
  let altMode : Fin N :=
    if lastMode.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have halt_ne : altMode ≠ lastMode := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [altMode] at hval
    by_cases h0 : lastMode.1 = 0
    · simp [h0] at hval
    · simp [h0] at hval
      exact h0 hval.symm
  let m : ℕ → Fin N := fun r ↦
    if hr : r < L then h.modes ⟨r, hr⟩
    else if (r - L) % 2 = 0 then altMode else lastMode
  let τ : ℕ → ℕ := fun r ↦
    if hr : r < L then h.dwells ⟨r, hr⟩ else τ_min
  let k : ℕ → ℕ := Nat.rec 0 (fun r acc ↦ acc + τ r)
  have hk0 : k 0 = 0 := rfl
  have hk_succ : ∀ r : ℕ, k (r + 1) = k r + τ r := fun _ ↦ rfl
  have hstep_ge : ∀ r : ℕ, τ_min ≤ k (r + 1) - k r := by
    intro r
    rw [hk_succ, Nat.add_sub_cancel_left]
    dsimp [τ]
    split_ifs with hr
    · exact h.dwells_ge ⟨r, hr⟩
    · exact le_rfl
  have hstep : ∀ r : ℕ, τ_min ≤ k (r + 1) - k r ∧ k (r + 1) - k r ≤ τ_max := by
    intro r
    refine ⟨hstep_ge r, ?_⟩
    rw [hk_succ, Nat.add_sub_cancel_left]
    dsimp [τ]
    split_ifs with hr
    · exact h.dwells_le ⟨r, hr⟩
    · exact hτ2
  have hadj : ∀ r : ℕ, m r ≠ m (r + 1) := by
    intro r
    dsimp [m]
    by_cases hr1 : r + 1 < L
    · have hr : r < L := Nat.lt_of_succ_lt hr1
      rw [dite_eq_left hr, dite_eq_left hr1]
      exact h.modes_adj_ne r hr1
    · by_cases hr : r < L
      · have heq_r : r = L - 1 := by omega
        subst heq_r
        rw [dite_eq_left hr, dite_eq_right hr1]
        have hsub : L - 1 + 1 - L = 0 := by omega
        simp only [hsub, Nat.zero_mod, ↓reduceIte]
        exact halt_ne.symm
      · rw [dite_eq_right hr, dite_eq_right hr1]
        split_ifs with hmod1 hmod2 hmod3
        · omega
        · exact halt_ne
        · exact halt_ne.symm
        · omega
  classical
  let σ : ℕ → Fin N := fun t ↦
    m (Classical.choose (exists_switch_interval hτ1 hk0 hstep_ge t))
  have hsig : ∀ r t : ℕ, k r ≤ t → t < k (r + 1) → σ t = m r := by
    intro r t hlo hhi
    dsimp [σ]
    have hspec := Classical.choose_spec (exists_switch_interval hτ1 hk0 hstep_ge t)
    have hmono : Monotone k := monotone_nat_of_le_succ fun j ↦ by
      have := hstep_ge j; omega
    have heq : Classical.choose (exists_switch_interval hτ1 hk0 hstep_ge t) = r := by
      by_contra hne
      rcases lt_trichotomy (Classical.choose (exists_switch_interval hτ1 hk0 hstep_ge t)) r with
        hlt | heq' | hgt
      · have hle : k (Classical.choose (exists_switch_interval hτ1 hk0 hstep_ge t) + 1) ≤ k r :=
          hmono (Nat.succ_le_of_lt hlt)
        omega
      · exact hne heq'
      · have hle : k (r + 1) ≤ k (Classical.choose (exists_switch_interval hτ1 hk0 hstep_ge t)) :=
          hmono (Nat.succ_le_of_lt hgt)
        omega
    rw [heq]
  have hk_prefix : ∀ r : ℕ, r ≤ L → k r = h.prefixTime r := by
    intro r
    induction r with
    | zero => intro _; simp [hk0]
    | succ r ih =>
      intro hr
      have hr_lt : r < L := Nat.lt_of_succ_le hr
      let idx : Fin L := ⟨r, hr_lt⟩
      rw [hk_succ, ih hr_lt.le, h.prefixTime_succ idx]
      dsimp [τ]
      rw [dite_eq_left hr_lt]
  have hN0 : 0 < N := by omega
  refine ⟨σ, mem_rangedDwellSet_iff.mpr (isRangedDwellSignal_iff.mpr
    ⟨hτ1, hτ2, k, m, hk0, hstep, hadj, hsig⟩), fun x₀ ↦ ?_⟩
  have htraj := h.trajectory_eq_stepVec_transitionMatrix A hN0 σ x₀ 0 (fun t ht ↦ by
    obtain ⟨ℓ, hlo, hhi⟩ := h.exists_stage_of_lt_totalTime ht
    rw [Nat.zero_add, hsig ℓ.1 t (by rw [hk_prefix ℓ.1 ℓ.2.le]; exact hlo)
      (by rw [hk_prefix (ℓ.1 + 1) ℓ.2]; exact hhi), h.modeAt_of_mem_stage hN0 ℓ hlo hhi]
    dsimp [m]
    exact dite_eq_left ℓ.2)
  simpa using htraj

end LSwitchingCycle

end Papers.arxiv_2105_14113

end
