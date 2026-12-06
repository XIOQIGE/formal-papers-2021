module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnd Hartmanns, "Correct Probabilistic
   Model Checking with Floating-Point Arithmetic", arXiv:2110.08785,
   https://arxiv.org/abs/2110.08785. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08785.IntervalIteration

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Safely-Rounded Interval Iteration (`SR-III` and `SR-SII`)

Formalizes Section 4 (`sec:CorrectII`, `alg:SII`, `main.tex:541-634`) of Arnd Hartmanns,
"Correct Probabilistic Model Checking with Floating-Point Arithmetic" (`arXiv:2110.08785`),
including both separate multiply-add (SSE/x87) and fused multiply-add (AVX-512 FMA) kernels,
rational probability loading, interleaved (`SR-III`) and sequential (`SR-SII`) sweep schedules,
`fesetround` call counts, upward-rounded stopping-criterion soundness, and interval containment.

## Main definitions

* `MulAddMode`, `FloatFormat.fpMulAdd`, `FloatFormat.loadProb`: multiply-add modes (separate
  SSE/x87 vs. AVX-512 FMA) and directed-rounded rational probability loading (`main.tex:554-557`).
* `fpExpect`, `MDP.fpTransBellman`, `MDP.srLowerOp`, `MDP.srUpperOp`: safely-rounded Bellman
  updates in any support summation order.
* `SRState`, `MDP.srIIIStep`, `MDP.srSIIStep`, `MDP.srIII`, `MDP.srSII`: interleaved (`SR-III`)
  and sequential (`SR-SII`, `alg:SII`) safely-rounded interval iteration, parameterized by an
  upper-bound unit clamp flag `clamp : Bool`.
* `srRelError`, `srEpsStop`: upward-rounded stopping condition (`main.tex:548-550`).

## Main results

* `srEpsStop_sound`: upward-rounded relative-error check never stops prematurely (`main.tex:550`).
* `MDP.srSIIStep_eq_srIIIStep`, `MDP.srSII_eq_srIII`: exact iterate equivalence between `SR-SII`
  and `SR-III`.
* `srIII_fesetround_calls`, `srSII_fesetround_calls`: `2 * n * m` vs. `2 * m` rounding-mode
  switches (`main.tex:603-609`).
* `MDP.srSII_sound_invariant`, `MDP.srIII_sound_invariant`, `MDP.srSII_pctl_sound`: sound
  interval containment `0 ≤ l_k(s) ≤ P_opt(◇ G)(s) ≤ u_k(s)` and PCTL soundness (`main.tex:560`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2110_08785

/-! ### Multiply-Add Modes and Rational Probability Loading -/

/-- Floating-point multiply-accumulate kernel mode (`main.tex:513, 627`). -/
inductive MulAddMode : Type
  /-- Separate rounded multiplication followed by rounded addition (x87 / SSE). -/
  | separate
  /-- Single-rounding fused multiply-add `fma(p, v, acc)` (AVX-512). -/
  | fma
  deriving DecidableEq, Repr

namespace FloatFormat

/-- Rounded multiply-accumulate `acc + p * v` under `mode` and rounding mode `rm`. -/
noncomputable def fpMulAdd (fmt : FloatFormat) (mode : MulAddMode) (rm : RoundingMode)
    (p v acc : ExtVal) : ExtVal :=
  match mode with
  | .separate => fmt.fpAdd rm acc (fmt.fpMul rm p v)
  | .fma => fmt.fpFMA rm p v acc

@[simp] theorem fpMulAdd_separate (fmt : FloatFormat) (rm : RoundingMode) (p v acc : ExtVal) :
    fmt.fpMulAdd .separate rm p v acc = fmt.fpAdd rm acc (fmt.fpMul rm p v) := by rfl

@[simp] theorem fpMulAdd_fma (fmt : FloatFormat) (rm : RoundingMode) (p v acc : ExtVal) :
    fmt.fpMulAdd .fma rm p v acc = fmt.fpFMA rm p v acc := by rfl

theorem fpMulAdd_nonneg_rtn (fmt : FloatFormat) (mode : MulAddMode) {p v acc : ExtVal}
    (hp : .fin 0 ≤ p) (hv : .fin 0 ≤ v) (hacc : .fin 0 ≤ acc) :
    .fin 0 ≤ fmt.fpMulAdd mode .rtn p v acc := by
  cases mode with
  | separate => exact fmt.fpAdd_nonneg_rtn hacc (fmt.fpMul_nonneg_rtn hp hv)
  | fma =>
    have h0 : fmt.fpFMA .rtn (.fin 0) (.fin 0) (.fin 0) = .fin 0 := by
      rw [fmt.fpFMA_fin, mul_zero, add_zero, fmt.round_rtn]
      exact fmt.roundDown_eq_self fmt.zero_isRepresentable
    rw [← h0]
    exact fmt.fpFMA_rtn_mono hp hv hacc le_rfl le_rfl le_rfl

theorem fpMulAdd_nonneg_rtp (fmt : FloatFormat) (mode : MulAddMode) {p v acc : ExtVal}
    (hp : .fin 0 ≤ p) (hv : .fin 0 ≤ v) (hacc : .fin 0 ≤ acc) :
    .fin 0 ≤ fmt.fpMulAdd mode .rtp p v acc := by
  cases mode with
  | separate => exact fmt.fpAdd_nonneg_rtp hacc (fmt.fpMul_nonneg_rtp hp hv)
  | fma =>
    have h0 : fmt.fpFMA .rtp (.fin 0) (.fin 0) (.fin 0) = .fin 0 := by
      rw [fmt.fpFMA_fin, mul_zero, add_zero, fmt.round_rtp]
      exact fmt.roundUp_eq_self fmt.zero_isRepresentable
    rw [← h0]
    exact fmt.fpFMA_rtp_mono hp hv hacc le_rfl le_rfl le_rfl

theorem fpMulAdd_rtn_mono (fmt : FloatFormat) (mode : MulAddMode)
    {p₁ p₂ v₁ v₂ a₁ a₂ : ExtVal} (hp : p₁ ≤ p₂) (hv : v₁ ≤ v₂) (ha : a₁ ≤ a₂)
    (hp₁ : .fin 0 ≤ p₁) (hv₁ : .fin 0 ≤ v₁) (ha₁ : .fin 0 ≤ a₁) :
    fmt.fpMulAdd mode .rtn p₁ v₁ a₁ ≤ fmt.fpMulAdd mode .rtn p₂ v₂ a₂ := by
  cases mode with
  | separate =>
    exact fmt.fpAdd_rtn_mono ha (fmt.fpMul_rtn_mono hp hv hp₁ hv₁) ha₁
      (fmt.fpMul_nonneg_rtn hp₁ hv₁)
  | fma => exact fmt.fpFMA_rtn_mono hp hv ha hp₁ hv₁ ha₁

theorem fpMulAdd_rtp_mono (fmt : FloatFormat) (mode : MulAddMode)
    {p₁ p₂ v₁ v₂ a₁ a₂ : ExtVal} (hp : p₁ ≤ p₂) (hv : v₁ ≤ v₂) (ha : a₁ ≤ a₂)
    (hp₁ : .fin 0 ≤ p₁) (hv₁ : .fin 0 ≤ v₁) (ha₁ : .fin 0 ≤ a₁) :
    fmt.fpMulAdd mode .rtp p₁ v₁ a₁ ≤ fmt.fpMulAdd mode .rtp p₂ v₂ a₂ := by
  cases mode with
  | separate =>
    exact fmt.fpAdd_rtp_mono ha (fmt.fpMul_rtp_mono hp hv hp₁ hv₁) ha₁
      (fmt.fpMul_nonneg_rtp hp₁ hv₁)
  | fma => exact fmt.fpFMA_rtp_mono hp hv ha hp₁ hv₁ ha₁

theorem fpMulAdd_rtn_le (fmt : FloatFormat) (mode : MulAddMode) {p v acc : ℚ}
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hacc : 0 ≤ acc) :
    fmt.fpMulAdd mode .rtn (.fin p) (.fin v) (.fin acc) ≤ .fin (acc + p * v) := by
  cases mode with
  | separate =>
    have hmul_le : fmt.fpMul .rtn (.fin p) (.fin v) ≤ .fin (p * v) := fmt.fpMul_rtn_le
    have hmul_nn : .fin 0 ≤ fmt.fpMul .rtn (.fin p) (.fin v) :=
      fmt.fpMul_nonneg_rtn (by simpa) (by simpa)
    exact le_trans (fmt.fpAdd_rtn_mono le_rfl hmul_le (by simpa) hmul_nn) fmt.fpAdd_rtn_le
  | fma =>
    have h := fmt.fpFMA_rtn_le (a := p) (b := v) (c := acc)
    rwa [add_comm] at h

theorem le_fpMulAdd_rtp (fmt : FloatFormat) (mode : MulAddMode) {p v acc : ℚ}
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hacc : 0 ≤ acc) :
    .fin (acc + p * v) ≤ fmt.fpMulAdd mode .rtp (.fin p) (.fin v) (.fin acc) := by
  cases mode with
  | separate =>
    have hmul_ge : .fin (p * v) ≤ fmt.fpMul .rtp (.fin p) (.fin v) := fmt.le_fpMul_rtp
    exact le_trans fmt.le_fpAdd_rtp
      (fmt.fpAdd_rtp_mono le_rfl hmul_ge (by simpa) (by simp [mul_nonneg hp hv]))
  | fma =>
    have h := fmt.le_fpFMA_rtp (a := p) (b := v) (c := acc)
    rwa [add_comm] at h

theorem fpMulAdd_rtn_isRepresentable (fmt : FloatFormat) (mode : MulAddMode) {p v acc : ExtVal}
    {r : ℚ} (hr : fmt.fpMulAdd mode .rtn p v acc = .fin r) :
    fmt.IsRepresentable r := by
  cases mode with
  | separate => exact fmt.fpAdd_rtn_isRepresentable hr
  | fma => exact fmt.fpFMA_rtn_isRepresentable hr

theorem fpMulAdd_rtp_isRepresentable (fmt : FloatFormat) (mode : MulAddMode) {p v acc : ExtVal}
    {r : ℚ} (hr : fmt.fpMulAdd mode .rtp p v acc = .fin r) :
    fmt.IsRepresentable r := by
  cases mode with
  | separate => exact fmt.fpAdd_rtp_isRepresentable hr
  | fma => exact fmt.fpFMA_rtp_isRepresentable hr

/-- Loading a rational transition probability `q = q.num / q.den` into floating point under
rounding mode `rm` (`main.tex:554-557`). -/
noncomputable def loadProb (fmt : FloatFormat) (rm : RoundingMode) (q : ℚ) : ExtVal :=
  fmt.fpDiv rm (.fin q.num) (.fin q.den)

theorem loadProb_eq_round (fmt : FloatFormat) (rm : RoundingMode) (q : ℚ) :
    fmt.loadProb rm q = fmt.round rm q := by
  unfold loadProb
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [fmt.fpDiv_fin_of_ne_zero rm hden, Rat.num_div_den]

theorem loadProb_rtn_le (fmt : FloatFormat) (q : ℚ) :
    fmt.loadProb .rtn q ≤ .fin q := by
  rw [loadProb_eq_round, round_rtn]
  exact fmt.roundDown_le q

theorem le_loadProb_rtp (fmt : FloatFormat) (q : ℚ) :
    .fin q ≤ fmt.loadProb .rtp q := by
  rw [loadProb_eq_round, round_rtp]
  exact fmt.le_roundUp q

theorem loadProb_rtn_nonneg (fmt : FloatFormat) {q : ℚ} (hq : 0 ≤ q) :
    .fin 0 ≤ fmt.loadProb .rtn q := by
  rw [loadProb_eq_round, round_rtn]
  exact fmt.le_roundDown_of_isRepresentable fmt.zero_isRepresentable hq

theorem loadProb_rtp_nonneg (fmt : FloatFormat) {q : ℚ} (hq : 0 ≤ q) :
    .fin 0 ≤ fmt.loadProb .rtp q :=
  le_trans ((ExtVal.fin_le_fin_iff 0 q).mpr hq) (fmt.le_loadProb_rtp q)

end FloatFormat

/-! ### Floating-Point Expectation and Bellman Operators -/

/-- Floating-point evaluation of `∑ s' ∈ suppList, μ(s') * v(s')` in order `suppList`
(`main.tex:551-557`). -/
noncomputable def fpExpect {S : Type*} [Fintype S] (fmt : FloatFormat) (mode : MulAddMode)
    (rm : RoundingMode) (suppList : List S) (μ : RatDist S) (v : S → ExtVal) : ExtVal :=
  suppList.foldl (fun acc s => fmt.fpMulAdd mode rm (fmt.loadProb rm (μ s)) (v s) acc) (.fin 0)

theorem fpExpect_eq_foldl {S : Type*} [Fintype S] (fmt : FloatFormat) (mode : MulAddMode)
    (rm : RoundingMode) (suppList : List S) (μ : RatDist S) (v : S → ExtVal) :
    fpExpect fmt mode rm suppList μ v =
      suppList.foldl (fun acc s => fmt.fpMulAdd mode rm (fmt.loadProb rm (μ s)) (v s) acc)
        (.fin 0) := by rfl

theorem fpExpect_nonneg_rtn {S : Type*} [Fintype S] (fmt : FloatFormat) (mode : MulAddMode)
    (suppList : List S) (μ : RatDist S) {v : S → ExtVal} (hv : ∀ s, .fin 0 ≤ v s) :
    .fin 0 ≤ fpExpect fmt mode .rtn suppList μ v := by
  unfold fpExpect
  suffices h : ∀ (l : List S) (acc : ExtVal), .fin 0 ≤ acc →
      .fin 0 ≤ l.foldl (fun a s => fmt.fpMulAdd mode .rtn (fmt.loadProb .rtn (μ s)) (v s) a) acc by
    exact h suppList (.fin 0) le_rfl
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons s rest ih =>
    intro acc hacc
    exact ih _ (fmt.fpMulAdd_nonneg_rtn mode (fmt.loadProb_rtn_nonneg (μ.nonneg s)) (hv s) hacc)

theorem fpExpect_nonneg_rtp {S : Type*} [Fintype S] (fmt : FloatFormat) (mode : MulAddMode)
    (suppList : List S) (μ : RatDist S) {v : S → ExtVal} (hv : ∀ s, .fin 0 ≤ v s) :
    .fin 0 ≤ fpExpect fmt mode .rtp suppList μ v := by
  unfold fpExpect
  suffices h : ∀ (l : List S) (acc : ExtVal), .fin 0 ≤ acc →
      .fin 0 ≤ l.foldl (fun a s => fmt.fpMulAdd mode .rtp (fmt.loadProb .rtp (μ s)) (v s) a) acc by
    exact h suppList (.fin 0) le_rfl
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons s rest ih =>
    intro acc hacc
    exact ih _ (fmt.fpMulAdd_nonneg_rtp mode (fmt.loadProb_rtp_nonneg (μ.nonneg s)) (hv s) hacc)

theorem fpExpect_rtn_mono {S : Type*} [Fintype S] (fmt : FloatFormat) (mode : MulAddMode)
    (suppList : List S) (μ : RatDist S) {v w : S → ExtVal}
    (hv : ∀ s, .fin 0 ≤ v s) (hvw : ∀ s, v s ≤ w s) :
    fpExpect fmt mode .rtn suppList μ v ≤ fpExpect fmt mode .rtn suppList μ w := by
  unfold fpExpect
  suffices h : ∀ (l : List S) (a₁ a₂ : ExtVal), .fin 0 ≤ a₁ → a₁ ≤ a₂ →
      l.foldl (fun a s => fmt.fpMulAdd mode .rtn (fmt.loadProb .rtn (μ s)) (v s) a) a₁ ≤
      l.foldl (fun a s => fmt.fpMulAdd mode .rtn (fmt.loadProb .rtn (μ s)) (w s) a) a₂ by
    exact h suppList (.fin 0) (.fin 0) le_rfl le_rfl
  intro l
  induction l with
  | nil => intro _ _ _ hle; exact hle
  | cons s rest ih =>
    intro a₁ a₂ ha₁ hle
    exact ih _ _
      (fmt.fpMulAdd_nonneg_rtn mode (fmt.loadProb_rtn_nonneg (μ.nonneg s)) (hv s) ha₁)
      (fmt.fpMulAdd_rtn_mono mode le_rfl (hvw s) hle
        (fmt.loadProb_rtn_nonneg (μ.nonneg s)) (hv s) ha₁)

theorem fpExpect_rtp_mono {S : Type*} [Fintype S] (fmt : FloatFormat) (mode : MulAddMode)
    (suppList : List S) (μ : RatDist S) {v w : S → ExtVal}
    (hv : ∀ s, .fin 0 ≤ v s) (hvw : ∀ s, v s ≤ w s) :
    fpExpect fmt mode .rtp suppList μ v ≤ fpExpect fmt mode .rtp suppList μ w := by
  unfold fpExpect
  suffices h : ∀ (l : List S) (a₁ a₂ : ExtVal), .fin 0 ≤ a₁ → a₁ ≤ a₂ →
      l.foldl (fun a s => fmt.fpMulAdd mode .rtp (fmt.loadProb .rtp (μ s)) (v s) a) a₁ ≤
      l.foldl (fun a s => fmt.fpMulAdd mode .rtp (fmt.loadProb .rtp (μ s)) (w s) a) a₂ by
    exact h suppList (.fin 0) (.fin 0) le_rfl le_rfl
  intro l
  induction l with
  | nil => intro _ _ _ hle; exact hle
  | cons s rest ih =>
    intro a₁ a₂ ha₁ hle
    exact ih _ _
      (fmt.fpMulAdd_nonneg_rtp mode (fmt.loadProb_rtp_nonneg (μ.nonneg s)) (hv s) ha₁)
      (fmt.fpMulAdd_rtp_mono mode le_rfl (hvw s) hle
        (fmt.loadProb_rtp_nonneg (μ.nonneg s)) (hv s) ha₁)

theorem fpExpect_rtn_isRepresentable {S : Type*} [Fintype S] (fmt : FloatFormat)
    (mode : MulAddMode) (suppList : List S) (μ : RatDist S) {v : S → ExtVal}
    {r : ℚ} (hr : fpExpect fmt mode .rtn suppList μ v = .fin r) :
    fmt.IsRepresentable r := by
  unfold fpExpect at hr
  suffices h : ∀ (l : List S) (acc : ExtVal),
      (∀ q, acc = .fin q → fmt.IsRepresentable q) →
      ∀ q, l.foldl (fun a s => fmt.fpMulAdd mode .rtn (fmt.loadProb .rtn (μ s)) (v s) a) acc =
        .fin q → fmt.IsRepresentable q by
    exact h suppList (.fin 0) (fun q hq => by
      injection hq with hq; subst hq; exact fmt.zero_isRepresentable) r hr
  intro l
  induction l with
  | nil => intro acc hrep q hq; exact hrep q hq
  | cons s rest ih =>
    intro acc _ q hq
    exact ih _ (fun a ha => fmt.fpMulAdd_rtn_isRepresentable mode ha) q hq

theorem fpExpect_rtp_isRepresentable {S : Type*} [Fintype S] (fmt : FloatFormat)
    (mode : MulAddMode) (suppList : List S) (μ : RatDist S) {v : S → ExtVal}
    {r : ℚ} (hr : fpExpect fmt mode .rtp suppList μ v = .fin r) :
    fmt.IsRepresentable r := by
  unfold fpExpect at hr
  suffices h : ∀ (l : List S) (acc : ExtVal),
      (∀ q, acc = .fin q → fmt.IsRepresentable q) →
      ∀ q, l.foldl (fun a s => fmt.fpMulAdd mode .rtp (fmt.loadProb .rtp (μ s)) (v s) a) acc =
        .fin q → fmt.IsRepresentable q by
    exact h suppList (.fin 0) (fun q hq => by
      injection hq with hq; subst hq; exact fmt.zero_isRepresentable) r hr
  intro l
  induction l with
  | nil => intro acc hrep q hq; exact hrep q hq
  | cons s rest ih =>
    intro acc _ q hq
    exact ih _ (fun a ha => fmt.fpMulAdd_rtp_isRepresentable mode ha) q hq

theorem extVal_fin_of_le_real {x : ExtVal} {r : ℝ}
    (hx₀ : .fin 0 ≤ x) (hxr : x.toEReal ≤ (r : EReal)) :
    ∃ q : ℚ, x = .fin q ∧ 0 ≤ q ∧ (q : ℝ) ≤ r := by
  cases x with
  | negInf => exact (ExtVal.not_fin_le_negInf 0 hx₀).elim
  | posInf =>
    rw [ExtVal.toEReal_posInf] at hxr
    exact (not_lt_of_ge hxr (EReal.coe_lt_top r)).elim
  | fin q =>
    rw [ExtVal.fin_le_fin_iff] at hx₀
    rw [ExtVal.toEReal_fin, EReal.coe_le_coe_iff] at hxr
    exact ⟨q, rfl, hx₀, hxr⟩

/-- Downward-rounded expectation under-approximates exact real expectation (`main.tex:551-557`). -/
theorem fpExpect_rtn_le_expect {S : Type*} [Fintype S] (fmt : FloatFormat) (mode : MulAddMode)
    {suppList : List S} (hnodup : suppList.Nodup) (μ : RatDist S) {v : S → ExtVal} {w : S → ℝ}
    (hv₀ : ∀ s, .fin 0 ≤ v s) (hw₀ : ∀ s, 0 ≤ w s)
    (hvw : ∀ s, (v s).toEReal ≤ (w s : EReal)) :
    (fpExpect fmt mode .rtn suppList μ v).toEReal ≤ (μ.expect w : EReal) := by
  classical
  have hfold : ∀ (l : List S) (acc : ExtVal) (accR : ℝ),
      l.Nodup → .fin 0 ≤ acc → acc.toEReal ≤ (accR : EReal) →
      (l.foldl (fun a s => fmt.fpMulAdd mode .rtn (fmt.loadProb .rtn (μ s)) (v s) a) acc).toEReal ≤
        ((accR + ∑ s ∈ l.toFinset, ((μ s : ℚ) : ℝ) * w s : ℝ) : EReal) := by
    intro l
    induction l with
    | nil =>
      intro acc accR _ _ hacc
      simpa using hacc
    | cons s rest ih =>
      intro acc accR hnd hacc₀ haccR
      rw [List.nodup_cons] at hnd
      obtain ⟨qacc, hqacc, hqacc₀, hqaccR⟩ := extVal_fin_of_le_real hacc₀ haccR
      obtain ⟨qv, hqv, hqv₀, hqvR⟩ := extVal_fin_of_le_real (hv₀ s) (hvw s)
      have hstep_le : fmt.fpMulAdd mode .rtn (fmt.loadProb .rtn (μ s)) (v s) acc ≤
          .fin (qacc + μ s * qv) := by
        rw [hqacc, hqv]
        refine le_trans (fmt.fpMulAdd_rtn_mono mode (fmt.loadProb_rtn_le (μ s)) le_rfl le_rfl
          (fmt.loadProb_rtn_nonneg (μ.nonneg s)) (by simpa) (by simpa)) ?_
        exact fmt.fpMulAdd_rtn_le mode (μ.nonneg s) hqv₀ hqacc₀
      have hstep_nn : .fin 0 ≤ fmt.fpMulAdd mode .rtn (fmt.loadProb .rtn (μ s)) (v s) acc :=
        fmt.fpMulAdd_nonneg_rtn mode (fmt.loadProb_rtn_nonneg (μ.nonneg s)) (hv₀ s) hacc₀
      have hstep_er : (fmt.fpMulAdd mode .rtn (fmt.loadProb .rtn (μ s)) (v s) acc).toEReal ≤
          ((accR + ((μ s : ℚ) : ℝ) * w s : ℝ) : EReal) := by
        refine le_trans (ExtVal.toEReal_mono hstep_le) ?_
        rw [ExtVal.toEReal_fin, EReal.coe_le_coe_iff]
        push_cast
        have hmul : ((μ s : ℚ) : ℝ) * (qv : ℝ) ≤ ((μ s : ℚ) : ℝ) * w s :=
          mul_le_mul_of_nonneg_left hqvR (by exact_mod_cast μ.nonneg s)
        linarith
      have hres := ih _ (accR + ((μ s : ℚ) : ℝ) * w s) hnd.2 hstep_nn hstep_er
      have hs_not : s ∉ rest.toFinset := by simpa using hnd.1
      have hsum_eq : accR + ((μ s : ℚ) : ℝ) * w s +
          ∑ x ∈ rest.toFinset, ((μ x : ℚ) : ℝ) * w x =
          accR + ∑ x ∈ (s :: rest).toFinset, ((μ x : ℚ) : ℝ) * w x := by
        rw [List.toFinset_cons, Finset.sum_insert hs_not]
        ring
      rwa [hsum_eq] at hres
  have h1 := hfold suppList (.fin 0) 0 hnodup le_rfl (by simp)
  refine le_trans h1 ?_
  rw [zero_add, EReal.coe_le_coe_iff, μ.expect_eq_sum]
  exact Finset.sum_le_univ_sum_of_nonneg fun s =>
    mul_nonneg (by exact_mod_cast μ.nonneg s) (hw₀ s)

/-- Upward-rounded expectation over-approximates exact real expectation whenever `suppList`
covers `μ.support` (`main.tex:551-557`). -/
theorem expect_le_fpExpect_rtp {S : Type*} [Fintype S] (fmt : FloatFormat) (mode : MulAddMode)
    {suppList : List S} (μ : RatDist S) (hnodup : suppList.Nodup)
    (hcover : ∀ s ∈ μ.support, s ∈ suppList) {v : S → ExtVal} {w : S → ℝ}
    (hv₀ : ∀ s, .fin 0 ≤ v s) (hw₀ : ∀ s, 0 ≤ w s)
    (hwv : ∀ s, (w s : EReal) ≤ (v s).toEReal) :
    (μ.expect w : EReal) ≤ (fpExpect fmt mode .rtp suppList μ v).toEReal := by
  classical
  have hfold : ∀ (l : List S) (acc : ExtVal) (accR : ℝ),
      l.Nodup → .fin 0 ≤ acc → 0 ≤ accR → (accR : EReal) ≤ acc.toEReal →
      ((accR + ∑ s ∈ l.toFinset, ((μ s : ℚ) : ℝ) * w s : ℝ) : EReal) ≤
        (l.foldl
          (fun a s => fmt.fpMulAdd mode .rtp (fmt.loadProb .rtp (μ s)) (v s) a) acc).toEReal := by
    intro l
    induction l with
    | nil =>
      intro acc accR _ _ _ hacc
      simpa using hacc
    | cons s rest ih =>
      intro acc accR hnd hacc₀ haccR₀ haccR
      rw [List.nodup_cons] at hnd
      have hstep_nn : .fin 0 ≤ fmt.fpMulAdd mode .rtp (fmt.loadProb .rtp (μ s)) (v s) acc :=
        fmt.fpMulAdd_nonneg_rtp mode (fmt.loadProb_rtp_nonneg (μ.nonneg s)) (hv₀ s) hacc₀
      have hstep_er : ((accR + ((μ s : ℚ) : ℝ) * w s : ℝ) : EReal) ≤
          (fmt.fpMulAdd mode .rtp (fmt.loadProb .rtp (μ s)) (v s) acc).toEReal := by
        cases hacc_eq : acc with
        | negInf => rw [hacc_eq] at hacc₀; exact (ExtVal.not_fin_le_negInf 0 hacc₀).elim
        | posInf =>
          have hpos : fmt.fpMulAdd mode .rtp (fmt.loadProb .rtp (μ s)) (v s) .posInf = .posInf := by
            cases mode with
            | separate => exact fmt.fpAdd_posInf_left .rtp _
            | fma =>
              exact fmt.fpFMA_posInf_right .rtp
                (fmt.fpMul_nonneg_rtp (fmt.loadProb_rtp_nonneg (μ.nonneg s)) (hv₀ s))
          rw [hpos, ExtVal.toEReal_posInf]
          exact le_top
        | fin qacc =>
          rw [hacc_eq, ExtVal.fin_le_fin_iff] at hacc₀
          rw [hacc_eq, ExtVal.toEReal_fin, EReal.coe_le_coe_iff] at haccR
          cases hv_eq : v s with
          | negInf =>
            have := hv₀ s; rw [hv_eq] at this; exact (ExtVal.not_fin_le_negInf 0 this).elim
          | posInf =>
            by_cases hμ0 : μ s = 0
            · have hge : fmt.fpMulAdd mode .rtp (.fin 0) (.fin 0) (.fin qacc) ≤
                  fmt.fpMulAdd mode .rtp (fmt.loadProb .rtp (μ s)) .posInf (.fin qacc) :=
                fmt.fpMulAdd_rtp_mono mode (fmt.loadProb_rtp_nonneg (μ.nonneg s))
                  (ExtVal.le_posInf _) le_rfl le_rfl le_rfl (by simpa)
              have hle_acc : .fin qacc ≤ fmt.fpMulAdd mode .rtp (.fin 0) (.fin 0) (.fin qacc) := by
                simpa using fmt.le_fpMulAdd_rtp mode (p := 0) (v := 0) (acc := qacc)
                  le_rfl le_rfl hacc₀
              refine le_trans ?_ (ExtVal.toEReal_mono (le_trans hle_acc hge))
              rw [ExtVal.toEReal_fin, EReal.coe_le_coe_iff, hμ0]
              simpa using haccR
            · have hμpos : 0 < μ s := lt_of_le_of_ne (μ.nonneg s) (Ne.symm hμ0)
              have hlp : .fin (μ s) ≤ fmt.loadProb .rtp (μ s) := fmt.le_loadProb_rtp (μ s)
              have hmul_pos : fmt.fpMul .rtp (fmt.loadProb .rtp (μ s)) .posInf = .posInf := by
                cases hlp_eq : fmt.loadProb .rtp (μ s) with
                | negInf => rw [hlp_eq] at hlp; exact (ExtVal.not_fin_le_negInf _ hlp).elim
                | posInf => exact fmt.fpMul_posInf_posInf .rtp
                | fin p =>
                  rw [hlp_eq, ExtVal.fin_le_fin_iff] at hlp
                  exact fmt.fpMul_fin_posInf_of_pos .rtp (lt_of_lt_of_le hμpos hlp)
              have hres_inf : fmt.fpMulAdd mode .rtp (fmt.loadProb .rtp (μ s)) .posInf (.fin qacc) =
                  .posInf := by
                cases mode with
                | separate =>
                  unfold FloatFormat.fpMulAdd
                  rw [hmul_pos]
                  exact fmt.fpAdd_posInf_right .rtp ((ExtVal.fin_le_fin_iff 0 qacc).mpr hacc₀)
                | fma =>
                  unfold FloatFormat.fpMulAdd
                  rw [fmt.fpFMA_of_mid_posInf, hmul_pos]
                  exact fmt.fpAdd_posInf_left .rtp _
              rw [hres_inf, ExtVal.toEReal_posInf]
              exact le_top
          | fin qv =>
            have hqv₀ : 0 ≤ qv := by
              have := hv₀ s; rwa [hv_eq, ExtVal.fin_le_fin_iff] at this
            have hqvR : w s ≤ (qv : ℝ) := by
              have := hwv s; rwa [hv_eq, ExtVal.toEReal_fin, EReal.coe_le_coe_iff] at this
            have hge : .fin (qacc + μ s * qv) ≤
                fmt.fpMulAdd mode .rtp (fmt.loadProb .rtp (μ s)) (.fin qv) (.fin qacc) :=
              le_trans (fmt.le_fpMulAdd_rtp mode (μ.nonneg s) hqv₀ hacc₀)
                (fmt.fpMulAdd_rtp_mono mode (fmt.le_loadProb_rtp (μ s)) le_rfl le_rfl
                  ((ExtVal.fin_le_fin_iff 0 _).mpr (μ.nonneg s)) (by simpa) (by simpa))
            refine le_trans ?_ (ExtVal.toEReal_mono hge)
            rw [ExtVal.toEReal_fin, EReal.coe_le_coe_iff]
            push_cast
            have hmul : ((μ s : ℚ) : ℝ) * w s ≤ ((μ s : ℚ) : ℝ) * (qv : ℝ) :=
              mul_le_mul_of_nonneg_left hqvR (by exact_mod_cast μ.nonneg s)
            linarith
      have hres := ih _ (accR + ((μ s : ℚ) : ℝ) * w s) hnd.2 hstep_nn
        (add_nonneg haccR₀ (mul_nonneg (by exact_mod_cast μ.nonneg s) (hw₀ s))) hstep_er
      have hs_not : s ∉ rest.toFinset := by simpa using hnd.1
      have hsum_eq : accR + ((μ s : ℚ) : ℝ) * w s +
          ∑ x ∈ rest.toFinset, ((μ x : ℚ) : ℝ) * w x =
          accR + ∑ x ∈ (s :: rest).toFinset, ((μ x : ℚ) : ℝ) * w x := by
        rw [List.toFinset_cons, Finset.sum_insert hs_not]
        ring
      rwa [hsum_eq] at hres
  have h1 := hfold suppList (.fin 0) 0 hnodup le_rfl le_rfl (by simp)
  refine le_trans ?_ h1
  rw [zero_add, EReal.coe_le_coe_iff, μ.expect_eq_sum_support]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => List.mem_toFinset.mpr (hcover s hs)) ?_
  intro s _ _
  exact mul_nonneg (by exact_mod_cast μ.nonneg s) (hw₀ s)

namespace MDP

variable {S : Type*} [Fintype S]

/-- Floating-point transition Bellman operator (`alg:SII:Lower`–`Upper`). -/
noncomputable def fpTransBellman (fmt : FloatFormat) (mode : MulAddMode) (rm : RoundingMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (opt : OptDir) (v : S → ExtVal) (s : S) : ExtVal :=
  match opt with
  | .max => (M.trans s).sup' (M.trans_nonempty s) (fun μ => fpExpect fmt mode rm (suppOrder μ) μ v)
  | .min => (M.trans s).inf' (M.trans_nonempty s) (fun μ => fpExpect fmt mode rm (suppOrder μ) μ v)

theorem fpTransBellman_of_singleton (fmt : FloatFormat) (mode : MulAddMode) (rm : RoundingMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (opt : OptDir) (v : S → ExtVal) {s : S}
    {μ : RatDist S} (hμ : M.trans s = {μ}) :
    M.fpTransBellman fmt mode rm suppOrder opt v s = fpExpect fmt mode rm (suppOrder μ) μ v := by
  let _ := (fmt.prec, suppOrder, M.init)
  cases opt <;> simp [fpTransBellman, hμ]

theorem exists_trans_eq_fpTransBellman (fmt : FloatFormat) (mode : MulAddMode) (rm : RoundingMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (opt : OptDir) (v : S → ExtVal) (s : S) :
    ∃ μ ∈ M.trans s, fpExpect fmt mode rm (suppOrder μ) μ v =
      M.fpTransBellman fmt mode rm suppOrder opt v s := by
  cases opt with
  | max =>
    obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image (M.trans s)
      (fun ν => fpExpect fmt mode rm (suppOrder ν) ν v) (M.trans_nonempty s)
    exact ⟨μ, hμ, le_antisymm
      (Finset.le_sup' (f := fun ν => fpExpect fmt mode rm (suppOrder ν) ν v) hμ)
      (Finset.sup'_le (M.trans_nonempty s) _ fun ν hν => hmax ν hν)⟩
  | min =>
    obtain ⟨μ, hμ, hmin⟩ := Finset.exists_min_image (M.trans s)
      (fun ν => fpExpect fmt mode rm (suppOrder ν) ν v) (M.trans_nonempty s)
    exact ⟨μ, hμ, le_antisymm (Finset.le_inf' (M.trans_nonempty s) _ fun ν hν => hmin ν hν)
      (Finset.inf'_le (f := fun ν => fpExpect fmt mode rm (suppOrder ν) ν v) hμ)⟩

theorem fpTransBellman_nonneg_rtn (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (opt : OptDir) {v : S → ExtVal}
    (hv : ∀ s, .fin 0 ≤ v s) (s : S) :
    .fin 0 ≤ M.fpTransBellman fmt mode .rtn suppOrder opt v s := by
  obtain ⟨μ, _, hμ⟩ := M.exists_trans_eq_fpTransBellman fmt mode .rtn suppOrder opt v s
  rw [← hμ]
  exact fpExpect_nonneg_rtn fmt mode (suppOrder μ) μ hv

theorem fpTransBellman_nonneg_rtp (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (opt : OptDir) {v : S → ExtVal}
    (hv : ∀ s, .fin 0 ≤ v s) (s : S) :
    .fin 0 ≤ M.fpTransBellman fmt mode .rtp suppOrder opt v s := by
  obtain ⟨μ, _, hμ⟩ := M.exists_trans_eq_fpTransBellman fmt mode .rtp suppOrder opt v s
  rw [← hμ]
  exact fpExpect_nonneg_rtp fmt mode (suppOrder μ) μ hv

theorem fpTransBellman_rtn_mono (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (opt : OptDir) {v w : S → ExtVal}
    (hv : ∀ s, .fin 0 ≤ v s) (hvw : ∀ s, v s ≤ w s) (s : S) :
    M.fpTransBellman fmt mode .rtn suppOrder opt v s ≤
      M.fpTransBellman fmt mode .rtn suppOrder opt w s := by
  cases opt with
  | max =>
    refine Finset.sup'_le (M.trans_nonempty s) _ fun μ hμ => ?_
    exact le_trans (fpExpect_rtn_mono fmt mode (suppOrder μ) μ hv hvw)
      (Finset.le_sup' (f := fun ν => fpExpect fmt mode .rtn (suppOrder ν) ν w) hμ)
  | min =>
    refine Finset.le_inf' (M.trans_nonempty s) _ fun μ hμ => ?_
    exact le_trans (Finset.inf'_le (f := fun ν => fpExpect fmt mode .rtn (suppOrder ν) ν v) hμ)
      (fpExpect_rtn_mono fmt mode (suppOrder μ) μ hv hvw)

theorem fpTransBellman_rtp_mono (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (opt : OptDir) {v w : S → ExtVal}
    (hv : ∀ s, .fin 0 ≤ v s) (hvw : ∀ s, v s ≤ w s) (s : S) :
    M.fpTransBellman fmt mode .rtp suppOrder opt v s ≤
      M.fpTransBellman fmt mode .rtp suppOrder opt w s := by
  cases opt with
  | max =>
    refine Finset.sup'_le (M.trans_nonempty s) _ fun μ hμ => ?_
    exact le_trans (fpExpect_rtp_mono fmt mode (suppOrder μ) μ hv hvw)
      (Finset.le_sup' (f := fun ν => fpExpect fmt mode .rtp (suppOrder ν) ν w) hμ)
  | min =>
    refine Finset.le_inf' (M.trans_nonempty s) _ fun μ hμ => ?_
    exact le_trans (Finset.inf'_le (f := fun ν => fpExpect fmt mode .rtp (suppOrder ν) ν v) hμ)
      (fpExpect_rtp_mono fmt mode (suppOrder μ) μ hv hvw)

/-- Initial lower vector for safely-rounded II: `.fin 1` on `S_1`, `.fin 0` elsewhere. -/
noncomputable def srInitLower (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) : ExtVal :=
  .fin (M.iiInitLower G opt s)

/-- Initial upper vector for safely-rounded II: `.fin 0` on `S_0`, `.fin 1` elsewhere. -/
noncomputable def srInitUpper (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) : ExtVal :=
  .fin (M.iiInitUpper G opt s)

theorem srInitLower_apply (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    M.srInitLower G opt s = .fin (M.iiInitLower G opt s) := by rfl

theorem srInitUpper_apply (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    M.srInitUpper G opt s = .fin (M.iiInitUpper G opt s) := by rfl

/-- Single-state safely-rounded lower update operator (`alg:SII:Lower`). -/
noncomputable def srLowerOp (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (v : S → ExtVal) (s : S) : ExtVal := by
  classical
  exact if s ∈ M.probZeroStates G opt ∪ M.probOneStates G opt then v s
    else M.fpTransBellman fmt mode .rtn suppOrder opt v s

theorem srLowerOp_of_mem_zero (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (v : S → ExtVal) {s : S} (hs : s ∈ M.probZeroStates G opt) :
    M.srLowerOp fmt mode suppOrder G opt v s = v s := by
  classical
  let _ := (fmt.prec, suppOrder); unfold srLowerOp
  have hmem : s ∈ M.probZeroStates G opt ∪ M.probOneStates G opt := Finset.mem_union_left _ hs
  simp only [hmem, ↓reduceIte]

theorem srLowerOp_of_mem_one (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (v : S → ExtVal) {s : S} (hs : s ∈ M.probOneStates G opt) :
    M.srLowerOp fmt mode suppOrder G opt v s = v s := by
  classical
  let _ := (fmt.prec, suppOrder); unfold srLowerOp
  have hmem : s ∈ M.probZeroStates G opt ∪ M.probOneStates G opt := Finset.mem_union_right _ hs
  simp only [hmem, ↓reduceIte]

theorem srLowerOp_of_notMem (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (v : S → ExtVal) {s : S}
    (hs0 : s ∉ M.probZeroStates G opt) (hs1 : s ∉ M.probOneStates G opt) :
    M.srLowerOp fmt mode suppOrder G opt v s =
      M.fpTransBellman fmt mode .rtn suppOrder opt v s := by
  classical
  unfold srLowerOp
  have hnot : s ∉ M.probZeroStates G opt ∪ M.probOneStates G opt := by
    rw [Finset.mem_union]; push Not; exact ⟨hs0, hs1⟩
  simp only [hnot, ↓reduceIte]

/-- Single-state safely-rounded upper update operator (`alg:SII:Upper`), with optional unit-interval
clamp `min (.fin 1) _` when `clamp = true` to guarantee antitonicity and finite termination. -/
noncomputable def srUpperOp (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (v : S → ExtVal) (s : S) : ExtVal := by
  classical
  exact if s ∈ M.probZeroStates G opt ∪ M.probOneStates G opt then v s
    else
      let raw := M.fpTransBellman fmt mode .rtp suppOrder opt v s
      if clamp then min (.fin 1) raw else raw

theorem srUpperOp_of_mem_zero (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (v : S → ExtVal) {s : S} (hs : s ∈ M.probZeroStates G opt) :
    M.srUpperOp fmt mode clamp suppOrder G opt v s = v s := by
  classical
  let _ := (fmt.prec, suppOrder); unfold srUpperOp
  have hmem : s ∈ M.probZeroStates G opt ∪ M.probOneStates G opt := Finset.mem_union_left _ hs
  simp only [hmem, ↓reduceIte]

theorem srUpperOp_of_mem_one (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (v : S → ExtVal) {s : S} (hs : s ∈ M.probOneStates G opt) :
    M.srUpperOp fmt mode clamp suppOrder G opt v s = v s := by
  classical
  let _ := (fmt.prec, suppOrder); unfold srUpperOp
  have hmem : s ∈ M.probZeroStates G opt ∪ M.probOneStates G opt := Finset.mem_union_right _ hs
  simp only [hmem, ↓reduceIte]

theorem srUpperOp_of_notMem_false (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (v : S → ExtVal) {s : S}
    (hs0 : s ∉ M.probZeroStates G opt) (hs1 : s ∉ M.probOneStates G opt) :
    M.srUpperOp fmt mode false suppOrder G opt v s =
      M.fpTransBellman fmt mode .rtp suppOrder opt v s := by
  classical
  unfold srUpperOp
  have hnot : s ∉ M.probZeroStates G opt ∪ M.probOneStates G opt := by
    rw [Finset.mem_union]; push Not; exact ⟨hs0, hs1⟩
  simp only [hnot, ↓reduceIte, Bool.false_eq_true]

theorem srUpperOp_of_notMem_true (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (v : S → ExtVal) {s : S}
    (hs0 : s ∉ M.probZeroStates G opt) (hs1 : s ∉ M.probOneStates G opt) :
    M.srUpperOp fmt mode true suppOrder G opt v s =
      min (.fin 1) (M.fpTransBellman fmt mode .rtp suppOrder opt v s) := by
  classical
  unfold srUpperOp
  have hnot : s ∉ M.probZeroStates G opt ∪ M.probOneStates G opt := by
    rw [Finset.mem_union]; push Not; exact ⟨hs0, hs1⟩
  simp only [hnot, ↓reduceIte]

theorem srLowerOp_nonneg (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    {v : S → ExtVal} (hv : ∀ u, .fin 0 ≤ v u) (s : S) :
    .fin 0 ≤ M.srLowerOp fmt mode suppOrder G opt v s := by
  classical
  unfold srLowerOp
  split_ifs
  · exact hv s
  · exact M.fpTransBellman_nonneg_rtn fmt mode suppOrder opt hv s

theorem srUpperOp_nonneg (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    {v : S → ExtVal} (hv : ∀ u, .fin 0 ≤ v u) (s : S) :
    .fin 0 ≤ M.srUpperOp fmt mode clamp suppOrder G opt v s := by
  classical
  unfold srUpperOp
  split_ifs
  · exact hv s
  · exact le_min ((ExtVal.fin_le_fin_iff 0 1).mpr zero_le_one)
      (M.fpTransBellman_nonneg_rtp fmt mode suppOrder opt hv s)
  · exact M.fpTransBellman_nonneg_rtp fmt mode suppOrder opt hv s

theorem srLowerOp_mono (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    {v w : S → ExtVal} (hv : ∀ u, .fin 0 ≤ v u) (hvw : ∀ u, v u ≤ w u) (s : S) :
    M.srLowerOp fmt mode suppOrder G opt v s ≤ M.srLowerOp fmt mode suppOrder G opt w s := by
  classical
  unfold srLowerOp
  split_ifs
  · exact hvw s
  · exact M.fpTransBellman_rtn_mono fmt mode suppOrder opt hv hvw s

theorem srUpperOp_mono (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    {v w : S → ExtVal} (hv : ∀ u, .fin 0 ≤ v u) (hvw : ∀ u, v u ≤ w u) (s : S) :
    M.srUpperOp fmt mode clamp suppOrder G opt v s ≤
      M.srUpperOp fmt mode clamp suppOrder G opt w s := by
  classical
  unfold srUpperOp
  split_ifs
  · exact hvw s
  · exact min_le_min_left _ (M.fpTransBellman_rtp_mono fmt mode suppOrder opt hv hvw s)
  · exact M.fpTransBellman_rtp_mono fmt mode suppOrder opt hv hvw s

theorem srLowerOp_le_optReachProb (fmt : FloatFormat) (mode : MulAddMode)
    {suppOrder : RatDist S → List S} (hnodup : ∀ μ, (suppOrder μ).Nodup)
    (M : MDP S) (G : Finset S) (opt : OptDir) {v : S → ExtVal}
    (hv₀ : ∀ u, .fin 0 ≤ v u) (hvp : ∀ u, (v u).toEReal ≤ (M.optReachProb G opt u : EReal))
    (s : S) :
    (M.srLowerOp fmt mode suppOrder G opt v s).toEReal ≤ (M.optReachProb G opt s : EReal) := by
  classical
  unfold srLowerOp
  split_ifs with h01
  · exact hvp s
  · rw [Finset.mem_union] at h01
    push Not at h01
    have hsG : s ∉ G := fun hG => h01.2 (M.subset_probOneStates G opt hG)
    have hbell := M.optReachProb_bellman G opt s
    rw [M.bellmanOp_of_notMem G opt _ hsG] at hbell
    rw [← hbell]
    cases opt with
    | max =>
      obtain ⟨μ, hμ, hμ_eq⟩ := M.exists_trans_eq_fpTransBellman fmt mode .rtn suppOrder .max v s
      rw [← hμ_eq]
      exact le_trans
        (fpExpect_rtn_le_expect fmt mode (hnodup μ) μ hv₀ (M.optReachProb_nonneg G .max) hvp)
        (EReal.coe_le_coe_iff.mpr (M.expect_le_transBellmanOp_max _ hμ))
    | min =>
      obtain ⟨μ, hμ, hμ_eq⟩ := M.exists_trans_eq_transBellmanOp .min (M.optReachProb G .min) s
      rw [← hμ_eq]
      exact le_trans
        (ExtVal.toEReal_mono
          (Finset.inf'_le (f := fun ν => fpExpect fmt mode .rtn (suppOrder ν) ν v) hμ))
        (fpExpect_rtn_le_expect fmt mode (hnodup μ) μ hv₀ (M.optReachProb_nonneg G .min) hvp)

theorem optReachProb_le_srUpperOp (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    {suppOrder : RatDist S → List S} (hnodup : ∀ μ, (suppOrder μ).Nodup)
    (hcover : ∀ μ, ∀ t ∈ μ.support, t ∈ suppOrder μ)
    (M : MDP S) (G : Finset S) (opt : OptDir) {v : S → ExtVal}
    (hv₀ : ∀ u, .fin 0 ≤ v u) (hpv : ∀ u, (M.optReachProb G opt u : EReal) ≤ (v u).toEReal)
    (s : S) :
    (M.optReachProb G opt s : EReal) ≤
      (M.srUpperOp fmt mode clamp suppOrder G opt v s).toEReal := by
  classical
  unfold srUpperOp
  split_ifs with h01 hc
  · exact hpv s
  · rw [Finset.mem_union] at h01
    push Not at h01
    have hsG : s ∉ G := fun hG => h01.2 (M.subset_probOneStates G opt hG)
    have hbell := M.optReachProb_bellman G opt s
    rw [M.bellmanOp_of_notMem G opt _ hsG] at hbell
    have hraw : (M.optReachProb G opt s : EReal) ≤
        (M.fpTransBellman fmt mode .rtp suppOrder opt v s).toEReal := by
      rw [← hbell]
      cases opt with
      | max =>
        obtain ⟨μ, hμ, hμ_eq⟩ := M.exists_trans_eq_transBellmanOp .max (M.optReachProb G .max) s
        rw [← hμ_eq]
        exact le_trans
          (expect_le_fpExpect_rtp fmt mode μ (hnodup μ) (hcover μ) hv₀
            (M.optReachProb_nonneg G .max) hpv)
          (ExtVal.toEReal_mono
            (Finset.le_sup' (f := fun ν => fpExpect fmt mode .rtp (suppOrder ν) ν v) hμ))
      | min =>
        obtain ⟨μ, hμ, hμ_eq⟩ := M.exists_trans_eq_fpTransBellman fmt mode .rtp suppOrder .min v s
        rw [← hμ_eq]
        exact le_trans (EReal.coe_le_coe_iff.mpr (M.transBellmanOp_min_le_expect _ hμ))
          (expect_le_fpExpect_rtp fmt mode μ (hnodup μ) (hcover μ) hv₀
            (M.optReachProb_nonneg G .min) hpv)
    have h1 : (M.optReachProb G opt s : EReal) ≤ (ExtVal.fin 1).toEReal := by
      rw [ExtVal.toEReal_fin]
      exact EReal.coe_le_coe_iff.mpr (by simpa using M.optReachProb_le_one G opt s)
    dsimp only
    rcases le_total (ExtVal.fin 1) (M.fpTransBellman fmt mode .rtp suppOrder opt v s) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  · rw [Finset.mem_union] at h01
    push Not at h01
    have hsG : s ∉ G := fun hG => h01.2 (M.subset_probOneStates G opt hG)
    have hbell := M.optReachProb_bellman G opt s
    rw [M.bellmanOp_of_notMem G opt _ hsG] at hbell
    rw [← hbell]
    cases opt with
    | max =>
      obtain ⟨μ, hμ, hμ_eq⟩ := M.exists_trans_eq_transBellmanOp .max (M.optReachProb G .max) s
      rw [← hμ_eq]
      exact le_trans
        (expect_le_fpExpect_rtp fmt mode μ (hnodup μ) (hcover μ) hv₀
          (M.optReachProb_nonneg G .max) hpv)
        (ExtVal.toEReal_mono
          (Finset.le_sup' (f := fun ν => fpExpect fmt mode .rtp (suppOrder ν) ν v) hμ))
    | min =>
      obtain ⟨μ, hμ, hμ_eq⟩ := M.exists_trans_eq_fpTransBellman fmt mode .rtp suppOrder .min v s
      rw [← hμ_eq]
      exact le_trans (EReal.coe_le_coe_iff.mpr (M.transBellmanOp_min_le_expect _ hμ))
        (expect_le_fpExpect_rtp fmt mode μ (hnodup μ) (hcover μ) hv₀
          (M.optReachProb_nonneg G .min) hpv)

/-! ### `SR-III` and `SR-SII` Sweep State Machines and Equivalence -/

/-- State of safely-rounded interval iteration after a sweep (`alg:SII`, `main.tex:568-596`). -/
@[ext]
structure SRState (S : Type*) where
  /-- Current lower-bound vector. -/
  lower : S → ExtVal
  /-- Current upper-bound vector. -/
  upper : S → ExtVal
  /-- Change flag tracking whether any entry changed during the last sweep. -/
  chg : Bool

/-- Initial state before iteration begins (`chg = true` to enter the loop). -/
noncomputable def srInitState (M : MDP S) (G : Finset S) (opt : OptDir) : SRState S :=
  ⟨M.srInitLower G opt, M.srInitUpper G opt, true⟩

/-- Single-state in-place update of a vector with change tracking. -/
noncomputable def srUpdateVec (op : (S → ExtVal) → S → ExtVal)
    (st : (S → ExtVal) × Bool) (s : S) : (S → ExtVal) × Bool := by
  classical
  let vnew := op st.1 s
  exact (fun t => if t = s then vnew else st.1 t, st.2 || decide (vnew ≠ st.1 s))

omit [Fintype S] in
theorem srUpdateVec_fst_self (op : (S → ExtVal) → S → ExtVal) (st : (S → ExtVal) × Bool) (s : S) :
    (srUpdateVec op st s).1 s = op st.1 s := by
  classical
  simp [srUpdateVec]

omit [Fintype S] in
theorem srUpdateVec_fst_of_ne (op : (S → ExtVal) → S → ExtVal) (st : (S → ExtVal) × Bool)
    {s t : S} (h : t ≠ s) : (srUpdateVec op st s).1 t = st.1 t := by
  classical
  simp [srUpdateVec, h]

omit [Fintype S] in
theorem srUpdateVec_snd (op : (S → ExtVal) → S → ExtVal) (st : (S → ExtVal) × Bool) (s : S) :
    (srUpdateVec op st s).2 = (st.2 || decide (op st.1 s ≠ st.1 s)) := (rfl)

/-- One sweep of `SR-III` (interleaved lower/upper updates per state, `main.tex:544-570`). -/
noncomputable def srIIIStep (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (st : SRState S) : SRState S :=
  order.foldl (fun acc s =>
    let lres := srUpdateVec (M.srLowerOp fmt mode suppOrder G opt) (acc.lower, acc.chg) s
    let ures := srUpdateVec (M.srUpperOp fmt mode clamp suppOrder G opt) (acc.upper, lres.2) s
    ⟨lres.1, ures.1, ures.2⟩) ⟨st.lower, st.upper, false⟩

/-- One sweep of `SR-SII` (sequential lower sweep then upper sweep, `alg:SII`,
`main.tex:575-601`). -/
noncomputable def srSIIStep (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (st : SRState S) : SRState S :=
  let lres := order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt)) (st.lower, false)
  let ures := order.foldl (srUpdateVec (M.srUpperOp fmt mode clamp suppOrder G opt))
    (st.upper, lres.2)
  ⟨lres.1, ures.1, ures.2⟩

/-- `k`-th iterate of `SR-III`. -/
noncomputable def srIII (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) : ℕ → SRState S
  | 0 => M.srInitState G opt
  | k + 1 => M.srIIIStep fmt mode clamp suppOrder G opt order
      (M.srIII fmt mode clamp suppOrder G opt order k)

/-- `k`-th iterate of `SR-SII` (`alg:SII`). -/
noncomputable def srSII (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) : ℕ → SRState S
  | 0 => M.srInitState G opt
  | k + 1 => M.srSIIStep fmt mode clamp suppOrder G opt order
      (M.srSII fmt mode clamp suppOrder G opt order k)

theorem srSII_zero_lower (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (s : S) :
    (M.srSII fmt mode clamp suppOrder G opt order 0).lower s = .fin (M.iiInitLower G opt s) :=
  by rfl

theorem srSII_zero_upper (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (s : S) :
    (M.srSII fmt mode clamp suppOrder G opt order 0).upper s = .fin (M.iiInitUpper G opt s) :=
  by rfl

theorem srSII_succ_lower (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (k : ℕ) :
    (M.srSII fmt mode clamp suppOrder G opt order (k + 1)).lower =
      (order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt))
        ((M.srSII fmt mode clamp suppOrder G opt order k).lower, false)).1 := by rfl

theorem srSII_succ_upper (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (k : ℕ) :
    (M.srSII fmt mode clamp suppOrder G opt order (k + 1)).upper =
      (order.foldl (srUpdateVec (M.srUpperOp fmt mode clamp suppOrder G opt))
        ((M.srSII fmt mode clamp suppOrder G opt order k).upper,
          (order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt))
            ((M.srSII fmt mode clamp suppOrder G opt order k).lower, false)).2)).1 := by rfl

theorem srSII_succ_chg (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (k : ℕ) :
    (M.srSII fmt mode clamp suppOrder G opt order (k + 1)).chg =
      (order.foldl (srUpdateVec (M.srUpperOp fmt mode clamp suppOrder G opt))
        ((M.srSII fmt mode clamp suppOrder G opt order k).upper,
          (order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt))
            ((M.srSII fmt mode clamp suppOrder G opt order k).lower, false)).2)).2 := by rfl

omit [Fintype S] in
theorem foldl_srUpdateVec_or (op : (S → ExtVal) → S → ExtVal) (order : List S)
    (v : S → ExtVal) (b : Bool) :
    order.foldl (srUpdateVec op) (v, b) =
      ((order.foldl (srUpdateVec op) (v, false)).1,
        b || (order.foldl (srUpdateVec op) (v, false)).2) := by
  induction order generalizing v b with
  | nil => simp
  | cons s rest ih =>
    simp only [List.foldl_cons]
    have hstep : srUpdateVec op (v, b) s =
        ((srUpdateVec op (v, false) s).1, b || (srUpdateVec op (v, false) s).2) := by
      classical
      simp [srUpdateVec]
    rw [hstep, ih (srUpdateVec op (v, false) s).1 (b || (srUpdateVec op (v, false) s).2)]
    rw [ih (srUpdateVec op (v, false) s).1 (srUpdateVec op (v, false) s).2]
    ext
    · rfl
    · simp [Bool.or_assoc]

/-- Exact single-sweep equivalence between `SR-SII` and `SR-III` (`main.tex:606-608`). -/
theorem srSIIStep_eq_srIIIStep (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (st : SRState S) :
    M.srSIIStep fmt mode clamp suppOrder G opt order st =
      M.srIIIStep fmt mode clamp suppOrder G opt order st := by
  set opL := M.srLowerOp fmt mode suppOrder G opt
  set opU := M.srUpperOp fmt mode clamp suppOrder G opt
  have hvec : ∀ (op : (S → ExtVal) → S → ExtVal) (v : S → ExtVal) (c : Bool) (s : S),
      (srUpdateVec op (v, c) s).1 = (srUpdateVec op (v, false) s).1 := fun _ _ _ _ => rfl
  have hchg : ∀ (op : (S → ExtVal) → S → ExtVal) (v : S → ExtVal) (c : Bool) (s : S),
      (srUpdateVec op (v, c) s).2 = (c || (srUpdateVec op (v, false) s).2) := by
    intro op v c s
    classical
    simp [srUpdateVec]
  have hIII : ∀ (l : List S) (lv uv : S → ExtVal) (b : Bool),
      l.foldl (fun (acc : SRState S) s =>
        let lres := srUpdateVec opL (acc.lower, acc.chg) s
        let ures := srUpdateVec opU (acc.upper, lres.2) s
        ⟨lres.1, ures.1, ures.2⟩) ⟨lv, uv, b⟩ =
      SRState.mk (l.foldl (srUpdateVec opL) (lv, false)).1
       (l.foldl (srUpdateVec opU) (uv, false)).1
       (b || (l.foldl (srUpdateVec opL) (lv, false)).2 ||
         (l.foldl (srUpdateVec opU) (uv, false)).2) := by
    intro l
    induction l with
    | nil => intro lv uv b; simp
    | cons s rest ih =>
      intro lv uv b
      simp only [List.foldl_cons]
      rw [ih, hvec opL lv b s, hvec opU uv _ s, hchg opU uv _ s, hchg opL lv b s]
      have hl := foldl_srUpdateVec_or opL rest (srUpdateVec opL (lv, false) s).1
        (srUpdateVec opL (lv, false) s).2
      have hu := foldl_srUpdateVec_or opU rest (srUpdateVec opU (uv, false) s).1
        (srUpdateVec opU (uv, false) s).2
      have h1 : (rest.foldl (srUpdateVec opL) (srUpdateVec opL (lv, false) s)).1 =
          (rest.foldl (srUpdateVec opL) ((srUpdateVec opL (lv, false) s).1, false)).1 := by
        simpa using congrArg Prod.fst hl
      have h2 : (rest.foldl (srUpdateVec opL) (srUpdateVec opL (lv, false) s)).2 =
          ((srUpdateVec opL (lv, false) s).2 ||
            (rest.foldl (srUpdateVec opL) ((srUpdateVec opL (lv, false) s).1, false)).2) := by
        simpa using congrArg Prod.snd hl
      have h3 : (rest.foldl (srUpdateVec opU) (srUpdateVec opU (uv, false) s)).1 =
          (rest.foldl (srUpdateVec opU) ((srUpdateVec opU (uv, false) s).1, false)).1 := by
        simpa using congrArg Prod.fst hu
      have h4 : (rest.foldl (srUpdateVec opU) (srUpdateVec opU (uv, false) s)).2 =
          ((srUpdateVec opU (uv, false) s).2 ||
            (rest.foldl (srUpdateVec opU) ((srUpdateVec opU (uv, false) s).1, false)).2) := by
        simpa using congrArg Prod.snd hu
      apply SRState.ext
      · exact h1.symm
      · exact h3.symm
      · dsimp only
        rw [h2, h4]
        cases b <;>
          cases (srUpdateVec opL (lv, false) s).2 <;>
          cases (rest.foldl (srUpdateVec opL) ((srUpdateVec opL (lv, false) s).1, false)).2 <;>
          cases (srUpdateVec opU (uv, false) s).2 <;>
          cases (rest.foldl (srUpdateVec opU) ((srUpdateVec opU (uv, false) s).1, false)).2 <;>
          rfl
  unfold srSIIStep srIIIStep
  change let lres := order.foldl (srUpdateVec opL) (st.lower, false)
    let ures := order.foldl (srUpdateVec opU) (st.upper, lres.2)
    SRState.mk lres.1 ures.1 ures.2 = _
  rw [hIII order st.lower st.upper false]
  have hu := foldl_srUpdateVec_or opU order st.upper
    (order.foldl (srUpdateVec opL) (st.lower, false)).2
  apply SRState.ext
  · rfl
  · simpa using congrArg Prod.fst hu
  · dsimp only
    rw [show (order.foldl (srUpdateVec opU)
        (st.upper, (order.foldl (srUpdateVec opL) (st.lower, false)).2)).2 =
        ((order.foldl (srUpdateVec opL) (st.lower, false)).2 ||
          (order.foldl (srUpdateVec opU) (st.upper, false)).2) by
      simpa using congrArg Prod.snd hu, Bool.false_or]

/-- Exact multi-iteration equivalence between `SR-SII` and `SR-III` (`main.tex:606-608`). -/
theorem srSII_eq_srIII (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (k : ℕ) :
    M.srSII fmt mode clamp suppOrder G opt order k =
      M.srIII fmt mode clamp suppOrder G opt order k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [srSII, srIII, ih]
    exact M.srSIIStep_eq_srIIIStep fmt mode clamp suppOrder G opt order _

/-! ### Instrumented `fesetround` Traces and Call Counts (`main.tex:603-609`) -/

/-- Rounding-mode-parameterized lower update operator for the instrumented x87/SSE model. -/
noncomputable def srLowerOpRM (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (rm : RoundingMode) (v : S → ExtVal) (s : S) : ExtVal := by
  classical
  exact if s ∈ M.probZeroStates G opt ∪ M.probOneStates G opt then v s
    else M.fpTransBellman fmt mode rm suppOrder opt v s

/-- Rounding-mode-parameterized upper update operator for the instrumented x87/SSE model. -/
noncomputable def srUpperOpRM (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (rm : RoundingMode) (v : S → ExtVal) (s : S) : ExtVal := by
  classical
  exact if s ∈ M.probZeroStates G opt ∪ M.probOneStates G opt then v s
    else
      let raw := M.fpTransBellman fmt mode rm suppOrder opt v s
      if clamp then min (.fin 1) raw else raw

theorem srLowerOpRM_rtn (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir) :
    M.srLowerOpRM fmt mode suppOrder G opt .rtn = M.srLowerOp fmt mode suppOrder G opt :=
  by rfl

theorem srUpperOpRM_rtp (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir) :
    M.srUpperOpRM fmt mode clamp suppOrder G opt .rtp =
      M.srUpperOp fmt mode clamp suppOrder G opt := by rfl

/-- Instrumented x87/SSE execution state tracking the active hardware rounding mode `curRM` and
the chronological log `fesetroundLog` of `fesetround` calls (`main.tex:580, 588, 603-609`). -/
@[ext]
structure SRHWState (S : Type*) extends SRState S where
  /-- Active hardware rounding mode in the x87/SSE control register. -/
  curRM : RoundingMode
  /-- Chronological trace of rounding modes passed to `fesetround`. -/
  fesetroundLog : List RoundingMode

/-- Hardware `fesetround(rm)` call: sets `curRM := rm` and appends `rm` to `fesetroundLog`. -/
def hwFesetround (rm : RoundingMode) (hw : SRHWState S) : SRHWState S :=
  { hw with curRM := rm, fesetroundLog := hw.fesetroundLog ++ [rm] }

/-- Initial instrumented hardware state before sweep `0`. -/
noncomputable def srInitHWState (M : MDP S) (G : Finset S) (opt : OptDir)
    (initRM : RoundingMode := .rne) : SRHWState S :=
  ⟨M.srInitState G opt, initRM, []⟩

/-- Single-state lower update executing under the active hardware rounding mode `hw.curRM`. -/
noncomputable def srHWUpdateLower (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (hw : SRHWState S) (s : S) : SRHWState S :=
  let lres := srUpdateVec (M.srLowerOpRM fmt mode suppOrder G opt hw.curRM) (hw.lower, hw.chg) s
  { hw with lower := lres.1, chg := lres.2 }

/-- Single-state upper update executing under the active hardware rounding mode `hw.curRM`. -/
noncomputable def srHWUpdateUpper (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (hw : SRHWState S) (s : S) : SRHWState S :=
  let ures := srUpdateVec (M.srUpperOpRM fmt mode clamp suppOrder G opt hw.curRM)
    (hw.upper, hw.chg) s
  { hw with upper := ures.1, chg := ures.2 }

/-- Instrumented `SR-III` sweep calling `fesetround` before every per-state lower and upper
update (`main.tex:603-604`). -/
noncomputable def srIIIHWStep (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (hw : SRHWState S) : SRHWState S :=
  order.foldl (fun acc s =>
    let acc₁ := M.srHWUpdateLower fmt mode suppOrder G opt (hwFesetround .rtn acc) s
    M.srHWUpdateUpper fmt mode clamp suppOrder G opt (hwFesetround .rtp acc₁) s)
    { hw with chg := false }

/-- Instrumented `SR-SII` sweep calling `fesetround` once before the lower sweep and once before
the upper sweep (`alg:SII`, `main.tex:580, 588, 606-609`). -/
noncomputable def srSIIHWStep (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (hw : SRHWState S) : SRHWState S :=
  let hw₁ := order.foldl (M.srHWUpdateLower fmt mode suppOrder G opt)
    (hwFesetround .rtn { hw with chg := false })
  order.foldl (M.srHWUpdateUpper fmt mode clamp suppOrder G opt) (hwFesetround .rtp hw₁)

/-- `m`-th iterate of instrumented `SR-III`. -/
noncomputable def srIIIHW (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (initRM : RoundingMode := .rne) : ℕ → SRHWState S
  | 0 => M.srInitHWState G opt initRM
  | m + 1 => M.srIIIHWStep fmt mode clamp suppOrder G opt order
      (M.srIIIHW fmt mode clamp suppOrder G opt order initRM m)

/-- `m`-th iterate of instrumented `SR-SII`. -/
noncomputable def srSIIHW (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (initRM : RoundingMode := .rne) : ℕ → SRHWState S
  | 0 => M.srInitHWState G opt initRM
  | m + 1 => M.srSIIHWStep fmt mode clamp suppOrder G opt order
      (M.srSIIHW fmt mode clamp suppOrder G opt order initRM m)

private theorem srIIIHWStep_foldl (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (l : List S) (hw : SRHWState S) :
    let res := l.foldl (fun acc s =>
      let acc₁ := M.srHWUpdateLower fmt mode suppOrder G opt (hwFesetround .rtn acc) s
      M.srHWUpdateUpper fmt mode clamp suppOrder G opt (hwFesetround .rtp acc₁) s) hw
    res.toSRState = l.foldl (fun acc s =>
      let lres := srUpdateVec (M.srLowerOp fmt mode suppOrder G opt) (acc.lower, acc.chg) s
      let ures := srUpdateVec (M.srUpperOp fmt mode clamp suppOrder G opt) (acc.upper, lres.2) s
      ⟨lres.1, ures.1, ures.2⟩) hw.toSRState ∧
    res.fesetroundLog.length = hw.fesetroundLog.length + 2 * l.length := by
  induction l generalizing hw with
  | nil => simp
  | cons s rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    let acc₁ := M.srHWUpdateLower fmt mode suppOrder G opt (hwFesetround .rtn hw) s
    let acc₂ := M.srHWUpdateUpper fmt mode clamp suppOrder G opt (hwFesetround .rtp acc₁) s
    have hstate : acc₂.toSRState =
        let lres := srUpdateVec (M.srLowerOp fmt mode suppOrder G opt) (hw.lower, hw.chg) s
        let ures := srUpdateVec (M.srUpperOp fmt mode clamp suppOrder G opt) (hw.upper, lres.2) s
        ⟨lres.1, ures.1, ures.2⟩ := rfl
    have hlen : acc₂.fesetroundLog.length = hw.fesetroundLog.length + 2 := by
      simp [acc₂, acc₁, srHWUpdateUpper, srHWUpdateLower, hwFesetround]
    obtain ⟨h1, h2⟩ := ih acc₂
    exact ⟨by simpa [hstate] using h1, by rw [h2, hlen]; ring⟩

/-- One instrumented `SR-III` sweep reproduces `srIIIStep` and executes `2 * order.length`
`fesetround` calls (`main.tex:603-604`). -/
theorem srIIIHWStep_spec (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (hw : SRHWState S) :
    (M.srIIIHWStep fmt mode clamp suppOrder G opt order hw).toSRState =
      M.srIIIStep fmt mode clamp suppOrder G opt order hw.toSRState ∧
    (M.srIIIHWStep fmt mode clamp suppOrder G opt order hw).fesetroundLog.length =
      hw.fesetroundLog.length + 2 * order.length :=
  M.srIIIHWStep_foldl fmt mode clamp suppOrder G opt order { hw with chg := false }

private theorem foldl_srHWUpdateLower (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (l : List S) (hw : SRHWState S) (hrm : hw.curRM = .rtn) :
    let res := l.foldl (M.srHWUpdateLower fmt mode suppOrder G opt) hw
    (res.lower, res.chg) =
      l.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt)) (hw.lower, hw.chg) ∧
    res.upper = hw.upper ∧ res.curRM = .rtn ∧ res.fesetroundLog = hw.fesetroundLog := by
  induction l generalizing hw with
  | nil => simp [hrm]
  | cons s rest ih =>
    simp only [List.foldl_cons]
    have hstep : M.srHWUpdateLower fmt mode suppOrder G opt hw s =
        { hw with
          lower := (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt) (hw.lower, hw.chg) s).1
          chg := (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt) (hw.lower, hw.chg) s).2 } := by
      simp [srHWUpdateLower, hrm, srLowerOpRM_rtn]
    rw [hstep]; exact ih _ hrm

private theorem foldl_srHWUpdateUpper (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (l : List S) (hw : SRHWState S) (hrm : hw.curRM = .rtp) :
    let res := l.foldl (M.srHWUpdateUpper fmt mode clamp suppOrder G opt) hw
    (res.upper, res.chg) =
      l.foldl (srUpdateVec (M.srUpperOp fmt mode clamp suppOrder G opt)) (hw.upper, hw.chg) ∧
    res.lower = hw.lower ∧ res.curRM = .rtp ∧ res.fesetroundLog = hw.fesetroundLog := by
  induction l generalizing hw with
  | nil => simp [hrm]
  | cons s rest ih =>
    simp only [List.foldl_cons]
    have hstep : M.srHWUpdateUpper fmt mode clamp suppOrder G opt hw s =
        { hw with
          upper := (srUpdateVec (M.srUpperOp fmt mode clamp suppOrder G opt)
            (hw.upper, hw.chg) s).1
          chg := (srUpdateVec (M.srUpperOp fmt mode clamp suppOrder G opt)
            (hw.upper, hw.chg) s).2 } := by
      simp [srHWUpdateUpper, hrm, srUpperOpRM_rtp]
    rw [hstep]; exact ih _ hrm

/-- One instrumented `SR-SII` sweep reproduces `srSIIStep` and executes exactly `2` `fesetround`
calls regardless of the number of states (`alg:SII`, `main.tex:580, 588, 606-609`). -/
theorem srSIIHWStep_spec (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (hw : SRHWState S) :
    (M.srSIIHWStep fmt mode clamp suppOrder G opt order hw).toSRState =
      M.srSIIStep fmt mode clamp suppOrder G opt order hw.toSRState ∧
    (M.srSIIHWStep fmt mode clamp suppOrder G opt order hw).fesetroundLog.length =
      hw.fesetroundLog.length + 2 := by
  dsimp only [srSIIHWStep]
  set hw₀ := hwFesetround .rtn { hw with chg := false }
  set hw₁ := order.foldl (M.srHWUpdateLower fmt mode suppOrder G opt) hw₀
  obtain ⟨hl1, hl2, _, hl4⟩ := M.foldl_srHWUpdateLower fmt mode suppOrder G opt order hw₀ rfl
  obtain ⟨hu1, hu2, _, hu4⟩ := M.foldl_srHWUpdateUpper fmt mode clamp suppOrder G opt order
    (hwFesetround .rtp hw₁) rfl
  have hL : (hw₁.lower, hw₁.chg) =
      order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt)) (hw.lower, false) := hl1
  have hup1 : hw₁.upper = hw.upper := hl2
  have hlen1 : hw₁.fesetroundLog.length = hw.fesetroundLog.length + 1 := by
    change (order.foldl _ hw₀).fesetroundLog.length = _
    rw [hl4]; simp [hw₀, hwFesetround]
  have hU :
      ((order.foldl (M.srHWUpdateUpper fmt mode clamp suppOrder G opt)
          (hwFesetround .rtp hw₁)).upper,
        (order.foldl (M.srHWUpdateUpper fmt mode clamp suppOrder G opt)
          (hwFesetround .rtp hw₁)).chg) =
        order.foldl (srUpdateVec (M.srUpperOp fmt mode clamp suppOrder G opt))
          (hw.upper, (order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt))
            (hw.lower, false)).2) := by
    rw [hu1]
    change order.foldl _ (hw₁.upper, hw₁.chg) = _
    rw [hup1, ← congrArg Prod.snd hL]
  refine ⟨SRState.ext ?_ (congrArg Prod.fst hU) (congrArg Prod.snd hU), ?_⟩
  · rw [hu2]; exact congrArg Prod.fst hL
  · rw [hu4]; simp [hwFesetround, hlen1]

/-- Instrumented `SR-III` computes the exact same iterates as `M.srIII` (`main.tex:603-604`). -/
theorem srIIIHW_toSRState (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (initRM : RoundingMode) (m : ℕ) :
    (M.srIIIHW fmt mode clamp suppOrder G opt order initRM m).toSRState =
      M.srIII fmt mode clamp suppOrder G opt order m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [srIIIHW, srIII, (M.srIIIHWStep_spec fmt mode clamp suppOrder G opt order _).1, ih]

/-- Instrumented `SR-SII` computes the exact same iterates as `M.srSII` (`alg:SII`,
`main.tex:606-609`). -/
theorem srSIIHW_toSRState (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (initRM : RoundingMode) (m : ℕ) :
    (M.srSIIHW fmt mode clamp suppOrder G opt order initRM m).toSRState =
      M.srSII fmt mode clamp suppOrder G opt order m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [srSIIHW, srSII, (M.srSIIHWStep_spec fmt mode clamp suppOrder G opt order _).1, ih]

/-- Number of `fesetround` calls executed by `SR-III` over `m` sweeps along `order`
(`main.tex:603-604`). -/
noncomputable def srIIIFesetroundCalls (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (m : ℕ) : ℕ :=
  (M.srIIIHW fmt mode clamp suppOrder G opt order .rne m).fesetroundLog.length

/-- Number of `fesetround` calls executed by `SR-SII` over `m` sweeps along `order`
(`main.tex:608-609`). -/
noncomputable def srSIIFesetroundCalls (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (m : ℕ) : ℕ :=
  (M.srSIIHW fmt mode clamp suppOrder G opt order .rne m).fesetroundLog.length

/-- `SR-III` executes `2 * order.length * m` calls to `fesetround` over `m` sweeps
(`main.tex:603-604`). -/
theorem srIII_fesetround_calls (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (m : ℕ) :
    M.srIIIFesetroundCalls fmt mode clamp suppOrder G opt order m = 2 * order.length * m := by
  unfold srIIIFesetroundCalls
  induction m with
  | zero => simp [srIIIHW, srInitHWState]
  | succ m ih =>
    rw [srIIIHW, (M.srIIIHWStep_spec fmt mode clamp suppOrder G opt order _).2, ih]; ring

/-- For any duplicate-free full traversal of an `n`-state MDP (`n = Fintype.card S`), `SR-III`
executes `2 * n * m` calls to `fesetround` over `m` sweeps (`main.tex:603-604`). -/
theorem srIII_fesetround_calls_full (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    {order : List S} (hnodup : order.Nodup) (hfull : ∀ s : S, s ∈ order) (m : ℕ) :
    M.srIIIFesetroundCalls fmt mode clamp suppOrder G opt order m =
      2 * Fintype.card S * m := by
  classical
  have hlen : order.length = Fintype.card S := by
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext s; simp [hfull s]
  rw [M.srIII_fesetround_calls fmt mode clamp suppOrder G opt order m, hlen]

/-- `SR-SII` executes `2 * m` calls to `fesetround` over `m` sweeps, independent of the number of
states (`main.tex:608-609`). -/
theorem srSII_fesetround_calls (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (m : ℕ) :
    M.srSIIFesetroundCalls fmt mode clamp suppOrder G opt order m = 2 * m := by
  unfold srSIIFesetroundCalls
  induction m with
  | zero => simp [srSIIHW, srInitHWState]
  | succ m ih =>
    rw [srSIIHW, (M.srSIIHWStep_spec fmt mode clamp suppOrder G opt order _).2, ih]; ring

theorem srSII_fesetround_le_srIII (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    {order : List S} (horder : 1 ≤ order.length) (m : ℕ) :
    M.srSIIFesetroundCalls fmt mode clamp suppOrder G opt order m ≤
      M.srIIIFesetroundCalls fmt mode clamp suppOrder G opt order m := by
  rw [M.srSII_fesetround_calls fmt mode clamp suppOrder G opt order m,
    M.srIII_fesetround_calls fmt mode clamp suppOrder G opt order m]
  have h1 : 2 * m ≤ 2 * m * order.length := Nat.le_mul_of_pos_right _ (by omega)
  linarith

/-! ### Soundness of Upward-Rounded Stopping Condition and `SR-SII`/`SR-III` Invariants -/

/-- Upward-rounded relative error `((u ⊖_↑ l) ⊘_↑ l)` (`main.tex:548-550`, `alg:SII:While`). -/
noncomputable def srRelError (fmt : FloatFormat) (l u : ExtVal) : ExtVal :=
  fmt.fpDiv .rtp (fmt.fpSub .rtp u l) l

/-- Upward-rounded relative-error stopping test (`main.tex:548-550`): never triggers prematurely. -/
def srEpsStop (fmt : FloatFormat) (l u : ExtVal) (ε : ℚ) : Prop :=
  srRelError fmt l u ≤ .fin ε

theorem srEpsStop_iff (fmt : FloatFormat) (l u : ExtVal) (ε : ℚ) :
    srEpsStop fmt l u ε ↔ fmt.fpDiv .rtp (fmt.fpSub .rtp u l) l ≤ .fin ε := by rfl

/-- Upward rounding of `(u - l) / l ≤ ε` guarantees exact `iiStopCond` (`main.tex:550`). -/
theorem srEpsStop_sound (fmt : FloatFormat) {l u ε : ℚ} (hl : 0 ≤ l) (hε : 0 ≤ ε)
    (hstop : srEpsStop fmt (.fin l) (.fin u) ε) : iiStopCond l u ε := by
  rw [iiStopCond_iff hl hε]
  by_cases hul : u ≤ l
  · exact Or.inl hul
  · right
    push Not at hul
    have hlpos : 0 < l := by
      apply Classical.byContradiction
      intro hnot
      have hl0 : l = 0 := le_antisymm (not_lt.mp hnot) hl
      have hsub_ge : .fin u ≤ fmt.fpSub .rtp (.fin u) (.fin l) := by
        rw [fmt.fpSub_fin, hl0, sub_zero, fmt.round_rtp]
        exact fmt.le_roundUp u
      have hsub_pos : ∀ d : ℚ, fmt.fpSub .rtp (.fin u) (.fin l) = .fin d → 0 < d := by
        intro d hd
        rw [hd, ExtVal.fin_le_fin_iff] at hsub_ge
        linarith
      unfold srEpsStop srRelError at hstop
      cases hs : fmt.fpSub .rtp (.fin u) (.fin l) with
      | negInf => rw [hs] at hsub_ge; exact (ExtVal.not_fin_le_negInf _ hsub_ge).elim
      | posInf =>
        rw [hs, hl0, fmt.fpDiv_posInf_fin_of_nonneg .rtp le_rfl] at hstop
        exact ExtVal.not_posInf_le_fin ε hstop
      | fin d =>
        have hdpos := hsub_pos d hs
        rw [hs, hl0, fmt.fpDiv_fin_zero_of_pos .rtp hdpos] at hstop
        exact ExtVal.not_posInf_le_fin ε hstop
    refine ⟨hlpos, ?_⟩
    have hrel := fmt.relDiff_le_fpDiv_rtp (l := l) (u := u) hlpos
    have hle : ExtVal.fin ((u - l) / l) ≤ .fin ε := le_trans hrel hstop
    exact (ExtVal.fin_le_fin_iff _ _).mp hle

theorem foldl_srLower_sound (fmt : FloatFormat) (mode : MulAddMode)
    {suppOrder : RatDist S → List S} (hnodup : ∀ μ, (suppOrder μ).Nodup)
    (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S)
    {v : S → ExtVal} {b : Bool}
    (hv₀ : ∀ s, .fin 0 ≤ v s) (hvp : ∀ s, (v s).toEReal ≤ (M.optReachProb G opt s : EReal)) :
    let res := order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt)) (v, b)
    (∀ s, .fin 0 ≤ res.1 s) ∧ (∀ s, (res.1 s).toEReal ≤ (M.optReachProb G opt s : EReal)) := by
  induction order generalizing v b with
  | nil => exact ⟨hv₀, hvp⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    refine ih (fun s => ?_) (fun s => ?_)
    · classical
      dsimp only [srUpdateVec]
      split_ifs with hsa
      · subst hsa; exact M.srLowerOp_nonneg fmt mode suppOrder G opt hv₀ s
      · exact hv₀ s
    · classical
      dsimp only [srUpdateVec]
      split_ifs with hsa
      · subst hsa; exact M.srLowerOp_le_optReachProb fmt mode hnodup G opt hv₀ hvp s
      · exact hvp s

private theorem foldl_srUpper_sound (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    {suppOrder : RatDist S → List S} (hnodup : ∀ μ, (suppOrder μ).Nodup)
    (hcover : ∀ μ, ∀ t ∈ μ.support, t ∈ suppOrder μ)
    (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S)
    {v : S → ExtVal} {b : Bool}
    (hv₀ : ∀ s, .fin 0 ≤ v s) (hpv : ∀ s, (M.optReachProb G opt s : EReal) ≤ (v s).toEReal) :
    let res := order.foldl (srUpdateVec (M.srUpperOp fmt mode clamp suppOrder G opt)) (v, b)
    (∀ s, .fin 0 ≤ res.1 s) ∧ (∀ s, (M.optReachProb G opt s : EReal) ≤ (res.1 s).toEReal) := by
  induction order generalizing v b with
  | nil => exact ⟨hv₀, hpv⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    refine ih (fun s => ?_) (fun s => ?_)
    · classical
      dsimp only [srUpdateVec]
      split_ifs with hsa
      · subst hsa; exact M.srUpperOp_nonneg fmt mode clamp suppOrder G opt hv₀ s
      · exact hv₀ s
    · classical
      dsimp only [srUpdateVec]
      split_ifs with hsa
      · subst hsa; exact M.optReachProb_le_srUpperOp fmt mode clamp hnodup hcover G opt hv₀ hpv s
      · exact hpv s

/-- Soundness invariant of `SR-SII` (`alg:SII`, `main.tex:560`): at every iteration `k` and state
`s`, `0 ≤ l_k(s) ≤ P_opt(◇ G)(s) ≤ u_k(s)` (for both separate and FMA kernels, clamped or
unclamped). -/
theorem srSII_sound_invariant (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    {suppOrder : RatDist S → List S} (hnodup : ∀ μ, (suppOrder μ).Nodup)
    (hcover : ∀ μ, ∀ t ∈ μ.support, t ∈ suppOrder μ)
    (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S) (k : ℕ) :
    let st := M.srSII fmt mode clamp suppOrder G opt order k
    (∀ s, .fin 0 ≤ st.lower s) ∧
    (∀ s, (st.lower s).toEReal ≤ (M.optReachProb G opt s : EReal)) ∧
    (∀ s, (M.optReachProb G opt s : EReal) ≤ (st.upper s).toEReal) := by
  suffices h : ∀ n,
      let st := M.srSII fmt mode clamp suppOrder G opt order n
      (∀ s, .fin 0 ≤ st.lower s) ∧
      (∀ s, (st.lower s).toEReal ≤ (M.optReachProb G opt s : EReal)) ∧
      (∀ s, .fin 0 ≤ st.upper s) ∧
      (∀ s, (M.optReachProb G opt s : EReal) ≤ (st.upper s).toEReal) by
    obtain ⟨h1, h2, _, h4⟩ := h k
    exact ⟨h1, h2, h4⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
    · simp only [srSII, srInitState, srInitLower, ExtVal.fin_le_fin_iff]
      by_cases hs : s ∈ M.probOneStates G opt
      · rw [M.iiInitLower_of_mem G opt hs]; norm_num
      · rw [M.iiInitLower_of_notMem G opt hs]
    · simp only [srSII, srInitState, srInitLower, ExtVal.toEReal_fin, EReal.coe_le_coe_iff]
      by_cases hs : s ∈ M.probOneStates G opt
      · rw [M.iiInitLower_of_mem G opt hs, (M.mem_probOneStates_iff G opt s).mp hs]; norm_num
      · rw [M.iiInitLower_of_notMem G opt hs]; simpa using M.optReachProb_nonneg G opt s
    · simp only [srSII, srInitState, srInitUpper, ExtVal.fin_le_fin_iff]
      by_cases hs : s ∈ M.probZeroStates G opt
      · rw [M.iiInitUpper_of_mem G opt hs]
      · rw [M.iiInitUpper_of_notMem G opt hs]; norm_num
    · simp only [srSII, srInitState, srInitUpper, ExtVal.toEReal_fin, EReal.coe_le_coe_iff]
      by_cases hs : s ∈ M.probZeroStates G opt
      · rw [M.iiInitUpper_of_mem G opt hs, (M.mem_probZeroStates_iff G opt s).mp hs]; norm_num
      · rw [M.iiInitUpper_of_notMem G opt hs]; simpa using M.optReachProb_le_one G opt s
  | succ n ih =>
    obtain ⟨hl₀, hlp, hu₀, hpu⟩ := ih
    have hL := M.foldl_srLower_sound fmt mode hnodup G opt order (b := false) hl₀ hlp
    have hU := M.foldl_srUpper_sound fmt mode clamp hnodup hcover G opt order
      (b := (order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt))
        ((M.srSII fmt mode clamp suppOrder G opt order n).lower, false)).2) hu₀ hpu
    exact ⟨hL.1, hL.2, hU.1, hU.2⟩

/-- Soundness invariant of `SR-III` (`main.tex:560`), immediate from `srSII_eq_srIII`. -/
theorem srIII_sound_invariant (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    {suppOrder : RatDist S → List S} (hnodup : ∀ μ, (suppOrder μ).Nodup)
    (hcover : ∀ μ, ∀ t ∈ μ.support, t ∈ suppOrder μ)
    (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S) (k : ℕ) :
    let st := M.srIII fmt mode clamp suppOrder G opt order k
    (∀ s, .fin 0 ≤ st.lower s) ∧
    (∀ s, (st.lower s).toEReal ≤ (M.optReachProb G opt s : EReal)) ∧
    (∀ s, (M.optReachProb G opt s : EReal) ≤ (st.upper s).toEReal) := by
  rw [← M.srSII_eq_srIII fmt mode clamp suppOrder G opt order k]
  exact M.srSII_sound_invariant fmt mode clamp hnodup hcover G opt order k

/-- Soundness of PCTL model checking on intervals returned by `SR-SII` (`main.tex:558-560`). -/
theorem srSII_pctl_sound (fmt : FloatFormat) (mode : MulAddMode) (clamp : Bool)
    {suppOrder : RatDist S → List S} (hnodup : ∀ μ, (suppOrder μ).Nodup)
    (hcover : ∀ μ, ∀ t ∈ μ.support, t ∈ suppOrder μ)
    (M : MDP S) (G : Finset S) (op : PCTLOp) (c : ℝ) (order : List S) (k : ℕ)
    {lq uq : ℚ}
    (hl : (M.srSII fmt mode clamp suppOrder G op.optDir order k).lower M.init = .fin lq)
    (hu : (M.srSII fmt mode clamp suppOrder G op.optDir order k).upper M.init = .fin uq) :
    (pctlCheckInterval op c (lq : ℝ) (uq : ℝ) = .pTrue → M.pctlSat M.init op c G) ∧
    (pctlCheckInterval op c (lq : ℝ) (uq : ℝ) = .pFalse → ¬M.pctlSat M.init op c G) := by
  obtain ⟨_, hlp, hpu⟩ := M.srSII_sound_invariant fmt mode clamp hnodup hcover G op.optDir order k
  have hl' : (lq : ℝ) ≤ M.optReachProb G op.optDir M.init := by
    have h := hlp M.init; rwa [hl, ExtVal.toEReal_fin, EReal.coe_le_coe_iff] at h
  have hu' : M.optReachProb G op.optDir M.init ≤ (uq : ℝ) := by
    have h := hpu M.init; rwa [hu, ExtVal.toEReal_fin, EReal.coe_le_coe_iff] at h
  exact ⟨pctlCheckInterval_true_sound M M.init op c G hl' hu',
    pctlCheckInterval_false_sound M M.init op c G hl' hu'⟩


end MDP

end Papers.arxiv_2110_08785
