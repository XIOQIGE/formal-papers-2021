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

public import Papers.arxiv_2109_08858.Storc

/-!
# STORC Convergence Guarantees (Theorem 19, 2 of Hazan and Luo 2016)

Formalizes the parameter schedules and three-case convergence guarantees (`Theorem 19`, `2` of
Hazan & Luo 2016, Appendix E) for `STORC` on compact convex sets under standard Lean axioms
(`arXiv:2109.08858v1`):
* Case (a) (`storc_expected_sub_le_convex_opt`): `∇f(x*) = 0`, all `S : ℕ`.
* Case (b) (`storc_expected_sub_le_lipschitz`): `G`-Lipschitz `finiteSumObj f` on `C`, `1 ≤ S`.
* Case (c) (`storc_expected_sub_le_stronglyConvex`): `τ`-strongly convex objective with repaired
  radius `D_s = min D (D * √(L / (τ * 2 ^ (s - 1))))`, `1 ≤ S`.

## Source correspondence & errata

* `main.tex:1882-1891` (`Theorem 19`, `2` of Hazan & Luo 2016): schedules `storcT_opt`,
  `storcM_opt`, `storcM_lip`, `storcD_sc`, `storcT_sc`, `storcM_sc`; Cases (a)-(c) above.
* `main.tex:1889` erratum: the source omits the square root and `min D` cap in `D_s`; we use
  `storcD_sc`. See `README.md#formalization-notes` and `ErrataCounterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08858

open MeasureTheory Optimization Set TauCeti
open scoped ENNReal RealInnerProductSpace

/-! ### STORC Parameter Schedules -/

section StorcSchedules

/-- Convex STORC epoch length `T_s = ⌈2 ^ (s / 2 + 2)⌉`. -/
def storcT_opt (s : ℕ) : ℕ := Nat.ceil ((2 : ℝ) ^ ((s : ℝ) / 2 + 2))
lemma storcT_opt_def (s : ℕ) :
    storcT_opt s = Nat.ceil ((2 : ℝ) ^ ((s : ℝ) / 2 + 2)) := by rfl
@[simp] lemma storcT_opt_apply (s : ℕ) :
    storcT_opt s = Nat.ceil ((2 : ℝ) ^ ((s : ℝ) / 2 + 2)) := by rfl

/-- `storcT_opt s` is at least `1` for every `s`. -/
lemma storcT_opt_pos (s : ℕ) : 1 ≤ storcT_opt s := by
  rw [storcT_opt_def]; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'

/-- Exact evaluation `storcT_opt 1 = 6`. -/
lemma storcT_opt_one : storcT_opt 1 = 6 := by
  rw [storcT_opt_def, Nat.ceil_eq_iff (by norm_num)]
  set r : ℝ := (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2 + 2)
  have hr_sq : r ^ 2 = 32 := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (((1 : ℕ) : ℝ) / 2 + 2) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hr_nn : 0 ≤ r := by positivity
  exact ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩

private lemma storcT_opt_pow_sq (s : ℕ) :
    ((2 : ℝ) ^ ((s : ℝ) / 2 + 2)) ^ 2 = (2 : ℝ) ^ (s + 4) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show ((s : ℝ) / 2 + 2) * ((2 : ℕ) : ℝ) = ((s + 4 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
private lemma storcT_opt_mul_succ_ge (s : ℕ) :
    (2 : ℝ) ^ (s + 4) ≤ (storcT_opt s : ℝ) * ((storcT_opt s : ℝ) + 1) := by
  have hsq := pow_le_pow_left₀ (by positivity)
    (by rw [storcT_opt_def]; exact Nat.le_ceil _ : (2 : ℝ) ^ ((s : ℝ) / 2 + 2) ≤ storcT_opt s) 2
  rw [storcT_opt_pow_sq] at hsq; nlinarith [Nat.cast_nonneg (α := ℝ) (storcT_opt s)]
private lemma storcT_opt_add_one_sq_le {s : ℕ} (hs : 1 ≤ s) :
    ((storcT_opt s : ℝ) + 1) ^ 2 ≤ 25 * (2 : ℝ) ^ s := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · rw [storcT_opt_one]; norm_num
  · have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) / 2 + 2) := (by norm_num : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ))
      ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [show (2 : ℝ) ≤ s by exact_mod_cast hs2])
    have hlt : (storcT_opt s : ℝ) < (2 : ℝ) ^ ((s : ℝ) / 2 + 2) + 1 := by
      rw [storcT_opt_def]; exact Nat.ceil_lt_add_one (by positivity)
    exact (pow_le_pow_left₀ (by positivity)
      (by linarith : (storcT_opt s : ℝ) + 1 ≤ 5 / 4 * (2 : ℝ) ^ ((s : ℝ) / 2 + 2)) 2).trans_eq
      (by rw [mul_pow, storcT_opt_pow_sq, pow_add]; norm_num; ring)

/-- Convex unconstrained-optimum STORC minibatch size `m_{s,t} = 900 * T_s`. -/
def storcM_opt (s _t : ℕ) : ℕ := 900 * storcT_opt s
lemma storcM_opt_def (s t : ℕ) : storcM_opt s t = 900 * storcT_opt s := by rfl
lemma storcM_opt_pos (s t : ℕ) : 1 ≤ storcM_opt s t := by
  rw [storcM_opt_def]; have := storcT_opt_pos s; omega

/-- Lipschitz convex STORC minibatch size
`m_{s,t} = ⌈700 * T_s + 24 * T_s * G * (t + 1) / (L * D)⌉`. -/
def storcM_lip (G L D : ℝ) (s t : ℕ) : ℕ :=
  Nat.ceil (700 * (storcT_opt s : ℝ) + 24 * (storcT_opt s : ℝ) * G * ((t : ℝ) + 1) / (L * D))
lemma storcM_lip_def (G L D : ℝ) (s t : ℕ) :
    storcM_lip G L D s t = Nat.ceil (700 * (storcT_opt s : ℝ) +
      24 * (storcT_opt s : ℝ) * G * ((t : ℝ) + 1) / (L * D)) := by rfl
lemma storcM_lip_ge {G L D : ℝ} (hG : 0 ≤ G) (hL : 0 < L) (hD : 0 < D) (s t : ℕ) :
    700 * storcT_opt s ≤ storcM_lip G L D s t := by
  rw [storcM_lip_def, ← Nat.ceil_natCast (R := ℝ) (700 * storcT_opt s)]
  refine Nat.ceil_mono ?_; push_cast
  linarith [show 0 ≤ 24 * (storcT_opt s : ℝ) * G * ((t : ℝ) + 1) / (L * D) by positivity]
lemma storcM_lip_pos {G L D : ℝ} (hG : 0 ≤ G) (hL : 0 < L) (hD : 0 < D) (s t : ℕ) :
    1 ≤ storcM_lip G L D s t := by
  have := storcT_opt_pos s; have := storcM_lip_ge hG hL hD s t; omega

/-- Strongly convex STORC effective radius `D_s = min D (D * √(L / (τ * 2 ^ (s - 1))))`
(repaired from the literal `L * D ^ 2 / (τ * 2 ^ (s - 1))` formula). -/
def storcD_sc (L τ D : ℝ) (s : ℕ) : ℝ :=
  min D (D * Real.sqrt (L / (τ * (2 : ℝ) ^ (s - 1))))
lemma storcD_sc_def (L τ D : ℝ) (s : ℕ) :
    storcD_sc L τ D s = min D (D * Real.sqrt (L / (τ * (2 : ℝ) ^ (s - 1)))) := by rfl
@[simp] lemma storcD_sc_apply (L τ D : ℝ) (s : ℕ) :
    storcD_sc L τ D s = min D (D * Real.sqrt (L / (τ * (2 : ℝ) ^ (s - 1)))) := by rfl
lemma storcD_sc_nonneg {L τ D : ℝ} (hD : 0 ≤ D) (s : ℕ) : 0 ≤ storcD_sc L τ D s := by
  rw [storcD_sc_apply]; exact le_min hD (mul_nonneg hD (Real.sqrt_nonneg _))
lemma storcD_sc_le (L τ D : ℝ) (s : ℕ) : storcD_sc L τ D s ≤ D := by
  rw [storcD_sc_apply]; exact min_le_left _ _
lemma storcD_sc_one {L τ D : ℝ} (hτ : 0 < τ) (hτL : τ ≤ L) (hD : 0 ≤ D) :
    storcD_sc L τ D 1 = D := by
  rw [storcD_sc_apply]; refine min_eq_left (le_mul_of_one_le_right hD ?_)
  rw [Nat.sub_self, pow_zero, mul_one, Real.one_le_sqrt]; exact (one_le_div hτ).2 hτL
lemma storcD_sc_sq_le {L τ D : ℝ} (hL : 0 ≤ L) (hτ : 0 < τ) (hD : 0 ≤ D) (s : ℕ) :
    storcD_sc L τ D s ^ 2 ≤ L * D ^ 2 / (τ * (2 : ℝ) ^ (s - 1)) := by
  have hle : storcD_sc L τ D s ≤ D * Real.sqrt (L / (τ * (2 : ℝ) ^ (s - 1))) := by
    rw [storcD_sc_apply]; exact min_le_right _ _
  refine (pow_le_pow_left₀ (storcD_sc_nonneg hD s) hle 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- Strongly convex STORC epoch length `T_s = ⌈√(32 * L / τ)⌉`. -/
def storcT_sc (L τ : ℝ) (_s : ℕ) : ℕ := Nat.ceil (Real.sqrt (32 * L / τ))
lemma storcT_sc_def (L τ : ℝ) (s : ℕ) :
    storcT_sc L τ s = Nat.ceil (Real.sqrt (32 * L / τ)) := by rfl
@[simp] lemma storcT_sc_apply (L τ : ℝ) (s : ℕ) :
    storcT_sc L τ s = Nat.ceil (Real.sqrt (32 * L / τ)) := by rfl
lemma storcT_sc_pos {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (s : ℕ) : 1 ≤ storcT_sc L τ s := by
  rw [storcT_sc_apply]
  exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.sqrt_pos.2 (by positivity))).ne'
private lemma storcT_sc_sq_ge {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (s : ℕ) :
    32 * L / τ ≤ (storcT_sc L τ s : ℝ) ^ 2 := by
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (by rw [storcT_sc_apply]; exact Nat.le_ceil _ : Real.sqrt (32 * L / τ) ≤ storcT_sc L τ s) 2
  rwa [Real.sq_sqrt (by positivity)] at hsq
private lemma storcT_sc_add_one_sq_le {L τ : ℝ} (hτ : 0 < τ) (hτL : τ ≤ L) (s : ℕ) :
    ((storcT_sc L τ s : ℝ) + 1) ^ 2 ≤ 128 * L / τ := by
  have hL : 0 < L := hτ.trans_le hτL
  have h2_le : (2 : ℝ) ≤ Real.sqrt (32 * L / τ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hτ).2 (by linarith))
  have hlt : (storcT_sc L τ s : ℝ) < Real.sqrt (32 * L / τ) + 1 := by
    rw [storcT_sc_apply]; exact Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  exact (pow_le_pow_left₀ (by positivity)
    (by linarith : (storcT_sc L τ s : ℝ) + 1 ≤ 2 * Real.sqrt (32 * L / τ)) 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)

/-- Strongly convex STORC minibatch size `m_{s,t} = ⌈5600 * T_s * L / τ⌉`. -/
def storcM_sc (L τ : ℝ) (s _t : ℕ) : ℕ :=
  Nat.ceil (5600 * (storcT_sc L τ s : ℝ) * L / τ)
lemma storcM_sc_def (L τ : ℝ) (s t : ℕ) :
    storcM_sc L τ s t = Nat.ceil (5600 * (storcT_sc L τ s : ℝ) * L / τ) := by rfl
lemma storcM_sc_pos {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (s t : ℕ) :
    1 ≤ storcM_sc L τ s t := by
  rw [storcM_sc_def]
  have hT : 0 < (storcT_sc L τ s : ℝ) := Nat.cast_pos.2 (storcT_sc_pos hL hτ s)
  exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'

end StorcSchedules

/-! ### Outer-Epoch Fubini Decomposition and Inner Variance Reduction Helpers -/

section StorcTowerAndHelpers

private def uniAvg {α : Type*} [Fintype α] (φ : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x : α, φ x
private abbrev avg2 {α β : Type*} [Fintype α] [Fintype β] (φ : α → β → ℝ) : ℝ :=
  uniAvg fun a ↦ uniAvg fun b ↦ φ a b
private lemma uniAvg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniAvg (fun _ : α ↦ c) = c := by
  simp only [uniAvg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.2 Fintype.card_ne_zero]
private lemma uniAvg_add {α : Type*} [Fintype α] (φ ψ : α → ℝ) :
    uniAvg (fun x ↦ φ x + ψ x) = uniAvg φ + uniAvg ψ := by
  simp only [uniAvg, Finset.sum_add_distrib]; ring
private lemma uniAvg_mul_left {α : Type*} [Fintype α] (c : ℝ) (φ : α → ℝ) :
    uniAvg (fun x ↦ c * φ x) = c * uniAvg φ := by
  simp only [uniAvg, ← Finset.mul_sum]; ring
private lemma uniAvg_le {α : Type*} [Fintype α] {φ ψ : α → ℝ} (h : ∀ x, φ x ≤ ψ x) :
    uniAvg φ ≤ uniAvg ψ :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ h x) (inv_nonneg.2 (Nat.cast_nonneg _))
private lemma uniAvg_prod {α β : Type*} [Fintype α] [Fintype β] (φ : α × β → ℝ) :
    uniAvg φ = avg2 (fun a b ↦ φ (a, b)) := by
  simp only [avg2, uniAvg, Fintype.card_prod, Fintype.sum_prod_type, ← Finset.mul_sum]
  push_cast; ring
private lemma avg2_le_const {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {φ : α → β → ℝ} {c : ℝ} (h : ∀ a b, φ a b ≤ c) : avg2 φ ≤ c :=
  (uniAvg_le fun a ↦ uniAvg_le fun b ↦ h a b).trans_eq (by simp only [uniAvg_const])
private lemma uniAvg2_combo3_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    {f : α → β → ℝ} {b₁ b₂ c : ℝ} {φ₁ φ₂ : α → β → ℝ} {ψ : α → ℝ}
    (h : ∀ x y, f x y ≤ 3 * (b₁ * φ₁ x y + b₂ * φ₂ x y + c * ψ x))
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hc : 0 ≤ c) {B₁ B₂ C : ℝ}
    (hφ₁ : avg2 φ₁ ≤ B₁) (hφ₂ : avg2 φ₂ ≤ B₂) (hψ : uniAvg ψ ≤ C) :
    avg2 f ≤ 3 * (b₁ * B₁ + b₂ * B₂ + c * C) := by
  have h1 (x) : uniAvg (f x) ≤ 3 * (b₁ * uniAvg (φ₁ x) + b₂ * uniAvg (φ₂ x) + c * ψ x) :=
    (uniAvg_le (h x)).trans_eq (by simp only [uniAvg_mul_left, uniAvg_add, uniAvg_const])
  have h2 : avg2 f ≤ 3 * (b₁ * avg2 φ₁ + b₂ * avg2 φ₂ + c * uniAvg ψ) :=
    (uniAvg_le h1).trans_eq (by simp only [avg2, uniAvg_mul_left, uniAvg_add])
  linarith only [h2, mul_le_mul_of_nonneg_left hφ₁ hb₁, mul_le_mul_of_nonneg_left hφ₂ hb₂,
    mul_le_mul_of_nonneg_left hψ hc]
private lemma nonempty_storcEpochTape {Ts n : ℕ} (hn : 0 < n) (m : ℕ → ℕ) :
    Nonempty (StorcEpochTape Ts m n) := ⟨fun _ _ ↦ ⟨0, hn⟩⟩
private lemma nonempty_storcTape {T : ℕ → ℕ} {m : ℕ → ℕ → ℕ} {n : ℕ} (hn : 0 < n) (S : ℕ) :
    Nonempty (StorcTape T m n S) := ⟨fun _ _ _ ↦ ⟨0, hn⟩⟩
private def storcTapeSuccEquiv (T : ℕ → ℕ) (m : ℕ → ℕ → ℕ) (n S : ℕ) :
    StorcTape T m n S × StorcEpochTape (T (S + 1)) (m (S + 1)) n ≃ StorcTape T m n (S + 1) where
  toFun p := Fin.lastCases (motive := fun s : Fin (S + 1) ↦
    StorcEpochTape (T (s.1 + 1)) (m (s.1 + 1)) n) p.2 p.1
  invFun ω := (fun s ↦ ω s.castSucc, ω (Fin.last S))
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext s k j; simp) (by simp)
  right_inv ω := funext fun s ↦ by
    induction s using Fin.lastCases with | last => simp | cast _ => simp

/-- At `S = 0`, the `storcMeasure` expectation of `Φ (storcRun ... 0 ω)` equals `Φ x0`. -/
theorem integral_storcMeasure_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (D L : ℝ) (Dseq : ℕ → ℝ) (T : ℕ → ℕ) (m : ℕ → ℕ → ℕ) {n : ℕ}
    (g : Fin n → E → E) (x0 : E) (Φ : E → ℝ) :
    ∫ ω, Φ (storcRun C D L Dseq T m g x0 0 ω) ∂storcMeasure T m n 0 = Φ x0 := by
  rw [integral_storcMeasure_eq_avg]
  have : Nonempty (StorcTape T m n 0) := ⟨fun s ↦ s.elim0⟩
  simp_rw [storcRun_zero]; exact uniAvg_const (α := StorcTape T m n 0) (Φ x0)

/-- Tower/Fubini expectation decomposition at epoch `S + 1`: splits `storcMeasure` over
`(S + 1)` epochs into outer average over `StorcTape T m n S` and inner average over
`StorcEpochTape (T (S + 1)) (m (S + 1)) n`. -/
theorem integral_storcMeasure_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (D L : ℝ) (Dseq : ℕ → ℝ) (T : ℕ → ℕ) (m : ℕ → ℕ → ℕ) {n : ℕ}
    (g : Fin n → E → E) (x0 : E) (S : ℕ) (Φ : E → ℝ) :
    ∫ ω, Φ (storcRun C D L Dseq T m g x0 (S + 1) ω) ∂storcMeasure T m n (S + 1) =
      (Fintype.card (StorcTape T m n S) : ℝ)⁻¹ * ∑ ω₀ : StorcTape T m n S,
        (Fintype.card (StorcEpochTape (T (S + 1)) (m (S + 1)) n) : ℝ)⁻¹ *
          ∑ batches : StorcEpochTape (T (S + 1)) (m (S + 1)) n,
            Φ (storcEpoch C D L (Dseq (S + 1)) (T (S + 1)) (m (S + 1)) g
              (storcRun C D L Dseq T m g x0 S ω₀) batches) := by
  let e := storcTapeSuccEquiv T m n S
  rw [integral_storcMeasure_eq_avg, ← Fintype.card_congr e, Fintype.card_prod,
    ← Fintype.sum_equiv e (fun p ↦ Φ (storcRun C D L Dseq T m g x0 (S + 1) (e p)))
      (fun ω ↦ Φ (storcRun C D L Dseq T m g x0 (S + 1) ω)) (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hsum : ∑ ω₀, ∑ batches, Φ (storcRun C D L Dseq T m g x0 (S + 1) (e (ω₀, batches))) =
      ∑ ω₀, ∑ batches, Φ (storcEpoch C D L (Dseq (S + 1)) (T (S + 1)) (m (S + 1)) g
        (storcRun C D L Dseq T m g x0 S ω₀) batches) :=
    Finset.sum_congr rfl fun ω₀ _ ↦ Finset.sum_congr rfl fun batches _ ↦ by
      rw [storcRun_succ]; simp only [e, storcTapeSuccEquiv, Equiv.coe_fn_mk,
        Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [hsum]; simp_rw [← Finset.mul_sum]; rw [Nat.cast_mul, mul_inv]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev compGradAvg (C : Set E) (D L Ds : ℝ) (Ts : ℕ) {n : ℕ} (m : ℕ → ℕ)
    (g : Fin n → E → E) (xTil : E) (batches : StorcEpochTape Ts m n) (k : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i (storcUnder (storcAlpha k)
    (storcInner C D L Ds Ts m g xTil batches (k - 1)).2
    (storcInner C D L Ds Ts m g xTil batches (k - 1)).1) - g i xTil‖ ^ 2
private abbrev epochStepVar {Ω₀ : Type*} [Fintype Ω₀] (C : Set E) (D L Ds : ℝ) {Ts n : ℕ}
    (m : ℕ → ℕ) (g : Fin n → E → E) (xTil : Ω₀ → E) {k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ Ts) : ℝ :=
  avg2 fun (ω₀ : Ω₀) (batches : StorcEpochTape Ts m n) ↦
    ‖let state := storcInner C D L Ds Ts m g (xTil ω₀) batches (k - 1)
     let xUnder := storcUnder (storcAlpha k) state.2 state.1
     storcMinibatchGrad g (xTil ω₀) xUnder (batches ⟨k - 1, by omega⟩) -
     finiteSumGrad g xUnder‖ ^ 2
private lemma storcInner_update_of_le (C : Set E) (D L Ds : ℝ) (Ts : ℕ) {n : ℕ} (m : ℕ → ℕ)
    (g : Fin n → E → E) (xTil : E) (batches : StorcEpochTape Ts m n)
    (j : Fin Ts) (b : Fin (m (j.1 + 1)) → Fin n) : ∀ r : ℕ, r ≤ j.1 →
      storcInner C D L Ds Ts m g xTil (Function.update batches j b) r =
        storcInner C D L Ds Ts m g xTil batches r := by
  intro r; induction r with
  | zero => intro _; rw [storcInner_zero, storcInner_zero]
  | succ k ih =>
    intro hk; have hkT : k < Ts := lt_of_lt_of_le (by omega) j.2.le
    rw [storcInner_succ_of_lt _ _ _ _ _ _ _ _ _ hkT, storcInner_succ_of_lt _ _ _ _ _ _ _ _ _ hkT,
      Function.update_of_ne (fun h ↦ by have : k = j.1 := congrArg Fin.val h; omega),
      ih (by omega)]
private lemma avg_epoch_grad_eq (C : Set E) (D L Ds : ℝ) (Ts : ℕ) {n : ℕ} (hn : 0 < n)
    (m : ℕ → ℕ) (g : Fin n → E → E) (xTil : E) (j : Fin Ts)
    (φ : E × E → (Fin (m (j.1 + 1)) → Fin n) → ℝ) :
    uniAvg (fun b : StorcEpochTape Ts m n ↦ φ (storcInner C D L Ds Ts m g xTil b j.1) (b j)) =
      avg2 (fun b s ↦ φ (storcInner C D L Ds Ts m g xTil b j.1) s) := by
  have : Nonempty (Fin (m (j.1 + 1)) → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  set inn := storcInner C D L Ds Ts m g xTil
  let e : StorcEpochTape Ts m n × (Fin (m (j.1 + 1)) → Fin n) ≃
      StorcEpochTape Ts m n × (Fin (m (j.1 + 1)) → Fin n) :=
    { toFun := fun p ↦ (Function.update p.1 j p.2, p.1 j)
      invFun := fun p ↦ (Function.update p.1 j p.2, p.1 j)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext k; by_cases hk : k = j <;> simp [hk]) (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext k; by_cases hk : k = j <;> simp [hk]) (by simp) }
  calc uniAvg (fun b : StorcEpochTape Ts m n ↦ φ (inn b j.1) (b j))
      = uniAvg (fun p : StorcEpochTape Ts m n × (Fin (m (j.1 + 1)) → Fin n) ↦
          φ (inn p.1 j.1) (p.1 j)) := by
        rw [uniAvg_prod]; exact congrArg uniAvg (funext fun _ ↦ (uniAvg_const _).symm)
    _ = uniAvg (fun p : StorcEpochTape Ts m n × (Fin (m (j.1 + 1)) → Fin n) ↦
          φ (inn p.1 j.1) p.2) := by
        simp only [uniAvg]
        rw [← Fintype.sum_equiv e (fun p ↦ φ (inn (e p).1 j.1) ((e p).1 j))
          (fun p ↦ φ (inn p.1 j.1) (p.1 j)) (fun _ ↦ rfl)]
        refine congrArg (_ * ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
        dsimp only [inn, e, Equiv.coe_fn_mk]
        rw [Function.update_self, storcInner_update_of_le C D L Ds Ts m g xTil p.1 j p.2 j.1 le_rfl]
    _ = avg2 (fun b s ↦ φ (inn b j.1) s) := uniAvg_prod _
private lemma storc_epoch_var_of_comp_avg {Ω₀ : Type*} [Fintype Ω₀]
    (C : Set E) (D L Ds : ℝ) {Ts n : ℕ} (hn : 0 < n) (m : ℕ → ℕ)
    (g : Fin n → E → E) (xTil : Ω₀ → E) {k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ Ts) (hmk : 1 ≤ m k)
    {bnd : ℝ} (hbnd : (m k : ℝ)⁻¹ * avg2 (fun ω₀ batches ↦
      compGradAvg C D L Ds Ts m g (xTil ω₀) batches k) ≤ bnd) :
    epochStepVar C D L Ds m g xTil hk1 hkT ≤ bnd := by
  let j : Fin Ts := ⟨k - 1, by omega⟩
  have hj_succ : j.1 + 1 = k := Nat.sub_add_cancel hk1
  refine (uniAvg_le (ψ := fun ω₀ ↦ (m k : ℝ)⁻¹ * uniAvg fun b ↦
      compGradAvg C D L Ds Ts m g (xTil ω₀) b k) fun ω₀ ↦ ?_).trans
    (by rw [uniAvg_mul_left]; exact hbnd)
  have hsplit := avg_epoch_grad_eq C D L Ds Ts hn m g (xTil ω₀) j fun st b ↦
    ‖let xU := storcUnder (storcAlpha k) st.2 st.1
     storcMinibatchGrad g (xTil ω₀) xU b - finiteSumGrad g xU‖ ^ 2
  dsimp only at hsplit
  change uniAvg (fun b ↦ ‖let st := storcInner C D L Ds Ts m g (xTil ω₀) b j.1
    let xU := storcUnder (storcAlpha k) st.2 st.1
    storcMinibatchGrad g (xTil ω₀) xU (b j) - finiteSumGrad g xU‖ ^ 2) ≤ _
  rw [hsplit, avg2, ← uniAvg_mul_left]; refine uniAvg_le fun b ↦ ?_
  set st := storcInner C D L Ds Ts m g (xTil ω₀) b j.1
  set xU := storcUnder (storcAlpha k) st.2 st.1
  have hcard : (Fintype.card (Fin (m (j.1 + 1)) → Fin n) : ℝ) = ((n ^ m (j.1 + 1) : ℕ) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  change (Fintype.card (Fin (m (j.1 + 1)) → Fin n) : ℝ)⁻¹ * ∑ s,
      ‖storcMinibatchGrad g (xTil ω₀) xU s - finiteSumGrad g xU‖ ^ 2 ≤ _
  rw [hcard]; exact (storcMinibatchGrad_var_le_comp_avg hn (by rw [hj_succ]; exact hmk)
    g (xTil ω₀) xU).trans_eq (by rw [hj_succ])
private lemma storc_epoch_var_one {Ω₀ : Type*} [Fintype Ω₀] [Nonempty Ω₀]
    (C : Set E) (D L Ds : ℝ) {Ts n : ℕ} (hn : 0 < n) (m : ℕ → ℕ)
    (g : Fin n → E → E) (xTil : Ω₀ → E) (hTs : 1 ≤ Ts) (hm1 : 1 ≤ m 1) :
    epochStepVar C D L Ds m g xTil le_rfl hTs ≤
      L ^ 2 * Ds ^ 2 / ((Ts : ℝ) * (((1 : ℕ) : ℝ) + 1) ^ 2) := by
  have : Nonempty (StorcEpochTape Ts m n) := nonempty_storcEpochTape hn m
  refine storc_epoch_var_of_comp_avg C D L Ds hn m g xTil le_rfl hTs hm1 ?_
  have hzero : ∀ ω₀ b, compGradAvg C D L Ds Ts m g (xTil ω₀) b 1 = 0 := fun ω₀ b ↦ by
    dsimp only [compGradAvg]
    rw [Nat.sub_self, storcInner_zero, storcUnder_apply, storcAlpha_apply]
    norm_num
  rw [show avg2 (fun (ω₀ : Ω₀) (batches : StorcEpochTape Ts m n) ↦
      compGradAvg C D L Ds Ts m g (xTil ω₀) batches 1) = 0 by simp_rw [hzero, avg2, uniAvg_const],
    mul_zero]; positivity
private lemma norm_add_three_sq_le (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have huv := norm_sub_sq_real u v; have hvw := norm_sub_sq_real v w
  have hwu := norm_sub_sq_real w u; have h1 := norm_add_sq_real (u + v) w
  have h2 := norm_add_sq_real u v; rw [inner_add_left] at h1; rw [real_inner_comm] at hwu
  linarith [sq_nonneg ‖u - v‖, sq_nonneg ‖v - w‖, sq_nonneg ‖w - u‖]
private lemma norm_sub_sq_le_two_mul (u v : E) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u + v‖]
private lemma avg_fin_le_const {n : ℕ} (hn : 0 < n) (φ : Fin n → ℝ) {c : ℝ} (h : ∀ i, φ i ≤ c) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, φ i ≤ c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [uniAvg, Fintype.card_fin] using (uniAvg_le h).trans_eq (uniAvg_const c)
private lemma avg_comp_grad_sub_sq_le_minOn {C : Set E} (hC : Convex ℝ C) {n : ℕ} {L : ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} (hconv : IsConvexSmoothFiniteSum L f g)
    {xStar : E} (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {z : E} (hz : z ∈ C) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i z - g i xStar‖ ^ 2 ≤
      2 * L * (finiteSumObj f z - finiteSumObj f xStar) := by
  have hL := hconv.L_pos
  have hbreg := avg_norm_grad_sub_sq_le hconv.n_pos hconv.convex_comp hconv.smooth_comp z xStar
  have hopt := inner_grad_sub_nonneg_of_isMinOn hC
    hconv.hasLipschitzGrad.hasFDerivAt hxStar hmin hz
  nlinarith
private lemma storc_comp_grad_split_of_norm_sq_le {C : Set E} {D Ds B : ℝ}
    (hC : HasBoundedDiam C D) {n Ts : ℕ} {L : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : IsConvexSmoothFiniteSum L f g) {xStar : E} (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) {m : ℕ → ℕ} {xTil : E} (hxTil : xTil ∈ C)
    (b : StorcEpochTape Ts m n) {k : ℕ} (hk : 1 ≤ k)
    (hdist : ‖(storcInner C D L Ds Ts m g xTil b (k - 1)).1 -
      (storcInner C D L Ds Ts m g xTil b (k - 1)).2‖ ^ 2 ≤ B) :
    compGradAvg C D L Ds Ts m g xTil b k ≤ 3 * (4 * L ^ 2 * B / ((k : ℝ) + 1) ^ 2 +
      2 * L * (finiteSumObj f (storcInner C D L Ds Ts m g xTil b (k - 1)).2 -
        finiteSumObj f xStar) + 2 * L * (finiteSumObj f xTil - finiteSumObj f xStar)) := by
  have hL := hconv.L_pos; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hconv.n_pos
  set st := storcInner C D L Ds Ts m g xTil b (k - 1)
  have hmem := storcInner_mem hC L Ds Ts m g hxTil b (k - 1)
  set xU := storcUnder (storcAlpha k) st.2 st.1
  have hu : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i xU - g i st.2‖ ^ 2 ≤
      4 * L ^ 2 * B / ((k : ℝ) + 1) ^ 2 := by
    refine avg_fin_le_const hconv.n_pos _ fun i ↦ ?_
    have hlip := (hconv.smooth_comp i).lipschitz xU st.2
    rw [show xU - st.2 = storcAlpha k • (st.1 - st.2) by
        dsimp only [xU]; rw [storcUnder_apply]; module,
      norm_smul, Real.norm_of_nonneg (storcAlpha_mem_Ioc hk).1.le] at hlip
    refine (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans ?_
    rw [mul_pow, mul_pow, storcAlpha_apply]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist (by positivity))
      (by positivity)).trans_eq (by field_simp; ring)
  have hsplit : ∀ i : Fin n, ‖g i xU - g i xTil‖ ^ 2 ≤ 3 * (‖g i xU - g i st.2‖ ^ 2 +
      ‖g i st.2 - g i xStar‖ ^ 2 + ‖g i xTil - g i xStar‖ ^ 2) := fun i ↦ by
    rw [show g i xU - g i xTil = (g i xU - g i st.2) + (g i st.2 - g i xStar) +
        (g i xStar - g i xTil) by abel, norm_sub_rev (g i xTil) (g i xStar)]
    exact norm_add_three_sq_le _ _ _
  have hsum : compGradAvg C D L Ds Ts m g xTil b k ≤
      3 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i xU - g i st.2‖ ^ 2 +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i st.2 - g i xStar‖ ^ 2 +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i xTil - g i xStar‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsplit i)
      (inv_nonneg.2 hn_pos.le)).trans_eq
      (by simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring)
  linarith [hu, avg_comp_grad_sub_sq_le_minOn hC.convex hconv hxStar hmin hmem.2,
    avg_comp_grad_sub_sq_le_minOn hC.convex hconv hxStar hmin hxTil]
private lemma storc_epoch_var_diam_of_le {Ω₀ : Type*} [Fintype Ω₀] [Nonempty Ω₀]
    {C : Set E} {D L : ℝ} (hC : HasBoundedDiam C D) {Ts n : ℕ} {m : ℕ → ℕ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} (hconv : IsConvexSmoothFiniteSum L f g)
    (xTil : Ω₀ → E) (hxTil : ∀ ω₀, xTil ω₀ ∈ C) {k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ Ts)
    (hmk : 1 ≤ m k) (hT_le : (Ts : ℝ) * ((k : ℝ) + 1) ^ 2 ≤ (m k : ℝ)) :
    epochStepVar C D L D m g xTil hk1 hkT ≤ L ^ 2 * D ^ 2 / ((Ts : ℝ) * ((k : ℝ) + 1) ^ 2) := by
  have hL := hconv.L_pos; have hn := hconv.n_pos
  have : Nonempty (StorcEpochTape Ts m n) := nonempty_storcEpochTape hn m
  refine storc_epoch_var_of_comp_avg C D L D hn m g xTil hk1 hkT hmk ?_
  have havg_c : avg2 (fun (ω₀ : Ω₀) (batches : StorcEpochTape Ts m n) ↦
      compGradAvg C D L D Ts m g (xTil ω₀) batches k) ≤ L ^ 2 * D ^ 2 :=
    avg2_le_const fun ω₀ b ↦ by
      have hmem := storcInner_mem hC L D Ts m g (hxTil ω₀) b (k - 1)
      have hα := storcAlpha_mem_Ioc hk1
      have hU : storcUnder (storcAlpha k) (storcInner C D L D Ts m g (xTil ω₀) b (k - 1)).2
          (storcInner C D L D Ts m g (xTil ω₀) b (k - 1)).1 ∈ C := by
        rw [storcUnder_apply]; exact hC.convex hmem.2 hmem.1 (sub_nonneg.2 hα.2) hα.1.le (by ring)
      have hdist := pow_le_pow_left₀ (norm_nonneg _) (hC.norm_sub_le hU (hxTil ω₀)) 2
      refine avg_fin_le_const hn _ fun i ↦ (pow_le_pow_left₀ (norm_nonneg _)
        ((hconv.smooth_comp i).lipschitz _ (xTil ω₀)) 2).trans
        (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hdist (by positivity))
  have hmk_pos : (0 : ℝ) < m k := Nat.cast_pos.2 hmk
  have hTs_pos : (0 : ℝ) < Ts := Nat.cast_pos.2 (hk1.trans hkT)
  refine (mul_le_mul_of_nonneg_left havg_c (inv_nonneg.2 hmk_pos.le)).trans ?_
  rw [inv_mul_eq_div, div_le_div_iff₀ hmk_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left hT_le (by positivity)
private lemma two_mul_L_sub_le {L R : ℝ} {k : ℕ} (hk2 : 2 ≤ k) :
    2 * L * (8 * L * R ^ 2 / (((k : ℝ) - 1) * (k : ℝ))) ≤
      72 * (L ^ 2 * R ^ 2 / ((k : ℝ) + 1) ^ 2) := by
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  rw [show 2 * L * (8 * L * R ^ 2 / (((k : ℝ) - 1) * (k : ℝ))) =
      16 * L ^ 2 * R ^ 2 / (((k : ℝ) - 1) * (k : ℝ)) by ring,
    show 72 * (L ^ 2 * R ^ 2 / ((k : ℝ) + 1) ^ 2) = 72 * L ^ 2 * R ^ 2 / ((k : ℝ) + 1) ^ 2 by ring,
    div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith [show ((k : ℝ) + 1) ^ 2 ≤ 9 / 2 * ((k : ℝ) - 1) * (k : ℝ) by nlinarith,
    show 0 ≤ 16 * L ^ 2 * R ^ 2 by positivity]
private lemma storc_convex_opt_arith {L D Ts mk avg : ℝ} {s k : ℕ}
    (hL : 0 < L) (hk2 : 2 ≤ k) (hkT : (k : ℝ) ≤ Ts) (hTs : 0 < Ts) (hmk : 0 < mk)
    (hm_ge : 700 * Ts ≤ mk) (hTs_bnd : (Ts + 1) ^ 2 ≤ 25 * (2 : ℝ) ^ s)
    (havg : avg ≤ 3 * (4 * L ^ 2 * D ^ 2 / ((k : ℝ) + 1) ^ 2 +
      2 * L * (8 * L * D ^ 2 / (((k : ℝ) - 1) * (k : ℝ))) + 2 * L * (L * D ^ 2 / (2 : ℝ) ^ s))) :
    mk⁻¹ * avg ≤ L ^ 2 * D ^ 2 / (Ts * ((k : ℝ) + 1) ^ 2) := by
  set x := L ^ 2 * D ^ 2 / ((k : ℝ) + 1) ^ 2; have hx_nn : 0 ≤ x := by positivity
  have ht3 : 2 * L * (L * D ^ 2 / (2 : ℝ) ^ s) ≤ 50 * x := by
    rw [show 2 * L * (L * D ^ 2 / (2 : ℝ) ^ s) = 2 * L ^ 2 * D ^ 2 / (2 : ℝ) ^ s by ring,
      show 50 * x = 50 * L ^ 2 * D ^ 2 / ((k : ℝ) + 1) ^ 2 by dsimp [x]; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hk_sq : ((k : ℝ) + 1) ^ 2 ≤ 25 * (2 : ℝ) ^ s :=
      (pow_le_pow_left₀ (by positivity) (by linarith : (k : ℝ) + 1 ≤ Ts + 1) 2).trans hTs_bnd
    nlinarith only [mul_le_mul_of_nonneg_left hk_sq (by positivity : 0 ≤ 2 * L ^ 2 * D ^ 2)]
  have havg2 : avg ≤ 700 * x := by
    have h4 : 4 * L ^ 2 * D ^ 2 / ((k : ℝ) + 1) ^ 2 = 4 * x := by dsimp [x]; ring
    linarith only [havg, two_mul_L_sub_le (L := L) (R := D) hk2, ht3, h4, hx_nn]
  refine (mul_le_mul_of_nonneg_left havg2 (inv_nonneg.2 hmk.le)).trans ?_
  rw [inv_mul_eq_div, div_le_div_iff₀ hmk (by positivity),
    show 700 * x * (Ts * ((k : ℝ) + 1) ^ 2) = 700 * Ts * (L ^ 2 * D ^ 2) by dsimp [x]; field_simp]
  exact (mul_le_mul_of_nonneg_right hm_ge (by positivity : 0 ≤ L ^ 2 * D ^ 2)).trans_eq
    (mul_comm _ _)
private lemma storc_convex_opt_epoch_step {Ω₀ : Type*} [Fintype Ω₀] [Nonempty Ω₀]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L : ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} (hconv : IsConvexSmoothFiniteSum L f g)
    {xStar : E} (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {s : ℕ} (hs : 1 ≤ s) {m : ℕ → ℕ}
    (hm : ∀ k ∈ Finset.Icc 1 (storcT_opt s), 700 * storcT_opt s ≤ m k)
    (xTil : Ω₀ → E) (hxTil_mem : ∀ ω₀ : Ω₀, xTil ω₀ ∈ C)
    (hxTil_sub : uniAvg (fun ω₀ ↦ finiteSumObj f (xTil ω₀) - finiteSumObj f xStar) ≤
      L * D ^ 2 / (2 : ℝ) ^ s) :
    avg2 (fun (ω₀ : Ω₀) (batches : StorcEpochTape (storcT_opt s) m n) ↦
      finiteSumObj f (storcEpoch C D L D (storcT_opt s) m g (xTil ω₀) batches) -
        finiteSumObj f xStar) ≤ L * D ^ 2 / (2 : ℝ) ^ (s + 1) := by
  set Ts := storcT_opt s
  have hTs : 1 ≤ Ts := storcT_opt_pos s; have hL := hconv.L_pos; have hn := hconv.n_pos
  have : Nonempty (StorcEpochTape Ts m n) := nonempty_storcEpochTape hn m
  have hm1 : ∀ k ∈ Finset.Icc 1 Ts, 1 ≤ m k := fun k hk ↦ by have := hm k hk; omega
  have hxTil_dist : uniAvg (fun ω₀ ↦ ‖xTil ω₀ - xStar‖ ^ 2) ≤ D ^ 2 :=
    (uniAvg_le fun ω₀ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (hC.norm_sub_le (hxTil_mem ω₀) hxStar) 2).trans_eq (uniAvg_const _)
  have hvar : ∀ k : ℕ, ∀ hk1 : 1 ≤ k, ∀ hkT : k ≤ Ts,
      epochStepVar C D L D m g xTil hk1 hkT ≤ L ^ 2 * D ^ 2 / ((Ts : ℝ) * ((k : ℝ) + 1) ^ 2) := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk1 hkT; have hmk : 1 ≤ m k := hm1 k (Finset.mem_Icc.2 ⟨hk1, hkT⟩)
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · exact (storc_epoch_var_one C D L D hn m g xTil hTs hmk).trans_eq
          (by simp only [Nat.cast_one])
      · refine storc_epoch_var_of_comp_avg C D L D hn m g xTil hk1 hkT hmk ?_
        have hbar_avg : avg2 (fun ω₀ (b : StorcEpochTape Ts m n) ↦
            finiteSumObj f (storcInner C D L D Ts m g (xTil ω₀) b (k - 1)).2 -
              finiteSumObj f xStar) ≤ 8 * L * D ^ 2 / (((k : ℝ) - 1) * (k : ℝ)) := by
          refine (storcEpoch_sub_le hC hconv hxStar hTs hm1 xTil hxTil_mem hxTil_dist
            (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ Ts)
            (fun j hj1 _ hjt ↦ ih j (by omega) hj1 (by omega))).trans_eq ?_
          rw [Nat.cast_sub hk1, Nat.cast_one]; ring
        have hpw : ∀ ω₀ b, compGradAvg C D L D Ts m g (xTil ω₀) b k ≤
            3 * ((4 * L ^ 2 * D ^ 2 / ((k : ℝ) + 1) ^ 2) * (1 : ℝ) +
              (2 * L) * (finiteSumObj f (storcInner C D L D Ts m g (xTil ω₀) b (k - 1)).2 -
                finiteSumObj f xStar) +
              (2 * L) * (finiteSumObj f (xTil ω₀) - finiteSumObj f xStar)) := fun ω₀ b ↦ by
          have hm0 := storcInner_mem hC L D Ts m g (hxTil_mem ω₀) b (k - 1)
          exact (storc_comp_grad_split_of_norm_sq_le hC hconv hxStar hmin (hxTil_mem ω₀) b hk1
            (pow_le_pow_left₀ (norm_nonneg _) (hC.norm_sub_le hm0.1 hm0.2) 2)).trans_eq (by ring)
        have havg_le := uniAvg2_combo3_le hpw (by positivity) (by positivity) (by positivity)
          (avg2_le_const fun _ _ ↦ le_rfl) hbar_avg hxTil_sub
        rw [mul_one] at havg_le
        exact storc_convex_opt_arith hL hk2 (by exact_mod_cast hkT) (Nat.cast_pos.2 hTs)
          (Nat.cast_pos.2 hmk) (by exact_mod_cast hm k (Finset.mem_Icc.2 ⟨hk1, hkT⟩))
          (storcT_opt_add_one_sq_le hs) havg_le
  have hsub := storcEpoch_sub_le hC hconv hxStar hTs hm1 xTil hxTil_mem hxTil_dist hTs le_rfl
    (fun k hk1 hkT _ ↦ hvar k hk1 hkT)
  simp_rw [storcEpoch_def]
  refine hsub.trans ?_; rw [div_le_div_iff₀ (by positivity) (by positivity),
    show 8 * L * D ^ 2 * (2 : ℝ) ^ (s + 1) = L * D ^ 2 * (2 : ℝ) ^ (s + 4) by
      rw [show s + 4 = (s + 1) + 3 by omega, pow_add]; ring]
  exact mul_le_mul_of_nonneg_left (storcT_opt_mul_succ_ge s) (by positivity)

end StorcTowerAndHelpers

/-! ### Three-Case Convergence Guarantees -/

section ConvergenceTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `∇f(x*) = 0`, STORC with `D_s = D`, `T_s = ⌈2 ^ (s / 2 + 2)⌉`, and `m_{s,t} = 900 * T_s`
achieves `𝔼[f(x̃^S) - f(x*)] ≤ L * D ^ 2 / 2 ^ (S + 1)` for every `S : ℕ`. -/
theorem storc_expected_sub_le_convex_opt {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    {n : ℕ} {L : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : IsConvexSmoothFiniteSum L f g)
    {x0 xStar : E} (hx0 : x0 ∈ C) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar)
    (hgrad : finiteSumGrad g xStar = 0) (S : ℕ) :
    ∫ ω, (finiteSumObj f
        (storcRun C D L (fun _ ↦ D) storcT_opt storcM_opt g x0 S ω) -
      finiteSumObj f xStar) ∂storcMeasure storcT_opt storcM_opt n S ≤
      L * D ^ 2 / (2 : ℝ) ^ (S + 1) := by
  have hL := hconv.L_pos; have hn := hconv.n_pos
  induction S with
  | zero =>
    rw [integral_storcMeasure_zero (Φ := fun x ↦ finiteSumObj f x - finiteSumObj f xStar)]
    have hsm := hconv.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq xStar x0
    rw [hgrad, inner_zero_left, add_zero] at hsm
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hC.norm_sub_le hx0 hxStar) 2]
  | succ S ih =>
    have : Nonempty (StorcTape storcT_opt storcM_opt n S) := nonempty_storcTape hn S
    rw [integral_storcMeasure_succ (Φ := fun x ↦ finiteSumObj f x - finiteSumObj f xStar)]
    refine storc_convex_opt_epoch_step hC hconv hxStar hmin (Nat.succ_pos S)
      (m := storcM_opt (S + 1)) (fun k _ ↦ by
        rw [storcM_opt_def]; change 700 * storcT_opt (S + 1) ≤ 900 * storcT_opt (S + 1); omega)
      (storcRun C D L (fun _ ↦ D) storcT_opt storcM_opt g x0 S)
      (fun ω₀ ↦ storcRun_mem hC L (fun _ ↦ D) storcT_opt storcM_opt g hx0 S ω₀)
      (by rwa [integral_storcMeasure_eq_avg] at ih)

private lemma storc_expected_sub_le_of_diam_zero {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    (hD0 : D = 0) {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (Dseq : ℕ → ℝ) (T : ℕ → ℕ) (m : ℕ → ℕ → ℕ)
    (f : Fin n → E → ℝ) (g : Fin n → E → E) {x0 xStar : E} (hx0 : x0 ∈ C) (hxStar : xStar ∈ C)
    (S : ℕ) :
    ∫ ω, (finiteSumObj f (storcRun C D L Dseq T m g x0 S ω) - finiteSumObj f xStar)
      ∂storcMeasure T m n S ≤ L * D ^ 2 / (2 : ℝ) ^ (S + 1) := by
  rw [integral_storcMeasure_eq_avg]
  simp_rw [show ∀ ω : StorcTape T m n S,
      finiteSumObj f (storcRun C D L Dseq T m g x0 S ω) - finiteSumObj f xStar = 0 from fun ω ↦ by
    have hnorm := le_antisymm ((hC.norm_sub_le (storcRun_mem hC L Dseq T m g hx0 S ω)
      hxStar).trans hD0.le) (norm_nonneg _)
    rw [sub_eq_zero.1 (norm_eq_zero.1 hnorm), sub_self], Finset.sum_const_zero, mul_zero]
  positivity

private lemma storc_lip_epoch_one {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    {n : ℕ} {L G : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : IsConvexSmoothFiniteSum L f g) (hG : 0 ≤ G) (hD_pos : 0 < D)
    (hlip : LipschitzOnWith (Real.toNNReal G) (finiteSumObj f) C)
    {x0 xStar : E} (hx0 : x0 ∈ C) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) :
    ∫ ω, (finiteSumObj f
        (storcRun C D L (fun _ ↦ D) storcT_opt (storcM_lip G L D) g x0 1 ω) -
      finiteSumObj f xStar) ∂storcMeasure storcT_opt (storcM_lip G L D) n 1 ≤
      L * D ^ 2 / (2 : ℝ) ^ (1 + 1) := by
  have hL := hconv.L_pos; have hn := hconv.n_pos
  set T1 := storcT_opt 1; set m1 := storcM_lip G L D 1
  have hT1_eq : T1 = 6 := storcT_opt_one; have hT1_pos : 1 ≤ T1 := storcT_opt_pos 1
  have hm1 : ∀ k ∈ Finset.Icc 1 T1, 1 ≤ m1 k := fun k _ ↦ storcM_lip_pos hG hL hD_pos 1 k
  let Ω0 := StorcTape storcT_opt (storcM_lip G L D) n 0
  have : Nonempty Ω0 := nonempty_storcTape hn 0
  have : Nonempty (StorcEpochTape T1 m1 n) := nonempty_storcEpochTape hn m1
  have hvar1 : ∀ k : ℕ, ∀ hk1 : 1 ≤ k, ∀ hkT : k ≤ T1, k ≤ T1 →
      epochStepVar C D L D m1 g (fun _ : Ω0 ↦ x0) hk1 hkT ≤
        L ^ 2 * D ^ 2 / ((T1 : ℝ) * ((k : ℝ) + 1) ^ 2) := by
    intro k hk1 hkT _; have hmk : 1 ≤ m1 k := hm1 k (Finset.mem_Icc.2 ⟨hk1, hkT⟩)
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · refine storc_epoch_var_of_comp_avg C D L D hn m1 g (fun _ : Ω0 ↦ x0) le_rfl hkT hmk ?_
      have hlip_val : finiteSumObj f x0 - finiteSumObj f xStar ≤ G * D := by
        have hd := (lipschitzOnWith_iff_dist_le_mul.1 hlip) x0 hx0 xStar hxStar
        rw [Real.coe_toNNReal G hG, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at hd
        nlinarith [(abs_le.1 hd).2, hC.norm_sub_le hx0 hxStar]
      have havg_c : avg2 (fun (_ω₀ : Ω0) (b : StorcEpochTape T1 m1 n) ↦
          compGradAvg C D L D T1 m1 g x0 b 1) ≤ 3 * L ^ 2 * D ^ 2 + 12 * L * G * D :=
        avg2_le_const fun _ b ↦ by
          have hs := storc_comp_grad_split_of_norm_sq_le hC hconv hxStar hmin hx0 b (k := 1)
            le_rfl (Ds := D) (B := 0) (by rw [Nat.sub_self, storcInner_zero, sub_self, norm_zero]
                                          norm_num)
          rw [Nat.sub_self, storcInner_zero, mul_zero, zero_div, zero_add] at hs
          linarith only [hs, mul_le_mul_of_nonneg_left hlip_val (show 0 ≤ 12 * L by positivity),
            show (0 : ℝ) ≤ 3 * L ^ 2 * D ^ 2 by positivity]
      have hm11 : 700 * (T1 : ℝ) + 48 * (T1 : ℝ) * G / (L * D) ≤ (m1 1 : ℝ) := by
        dsimp only [m1, T1]; rw [storcM_lip_def]
        exact (le_of_eq (by push_cast; ring)).trans (Nat.le_ceil _)
      have hm11_pos : (0 : ℝ) < m1 1 := Nat.cast_pos.2 hmk
      refine (mul_le_mul_of_nonneg_left havg_c (inv_nonneg.2 hm11_pos.le)).trans ?_
      rw [inv_mul_eq_div, div_le_div_iff₀ hm11_pos (by positivity),
        show ((1 : ℕ) : ℝ) = 1 by norm_num]
      have hmul_m : 700 * (T1 : ℝ) * L ^ 2 * D ^ 2 + 48 * (T1 : ℝ) * L * G * D ≤
          L ^ 2 * D ^ 2 * (m1 1 : ℝ) :=
        (le_of_eq (by field_simp [hL.ne', hD_pos.ne'])).trans
          ((mul_le_mul_of_nonneg_right hm11 (by positivity : 0 ≤ L ^ 2 * D ^ 2)).trans_eq
            (mul_comm _ _))
      linarith only [hmul_m, show (0 : ℝ) ≤ (T1 : ℝ) * L ^ 2 * D ^ 2 by positivity]
    · refine storc_epoch_var_diam_of_le hC hconv (fun _ : Ω0 ↦ x0) (fun _ ↦ hx0) hk1 hkT hmk ?_
      have hk6 : (k : ℝ) ≤ 6 := by exact_mod_cast hkT.trans_eq hT1_eq
      exact (mul_le_mul_of_nonneg_left (by nlinarith : ((k : ℝ) + 1) ^ 2 ≤ 700)
        (Nat.cast_nonneg _)).trans ((mul_comm _ 700).le.trans
        (by exact_mod_cast storcM_lip_ge hG hL hD_pos 1 k))
  have hsub1 := storcEpoch_sub_le hC hconv hxStar hT1_pos hm1 (fun _ : Ω0 ↦ x0) (fun _ ↦ hx0)
    (by
      change uniAvg (fun _ : Ω0 ↦ ‖x0 - xStar‖ ^ 2) ≤ D ^ 2
      rw [uniAvg_const]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC.norm_sub_le hx0 hxStar) 2)
    hT1_pos le_rfl hvar1
  rw [integral_storcMeasure_succ (Φ := fun x ↦ finiteSumObj f x - finiteSumObj f xStar)]
  simp_rw [storcEpoch_def, storcRun_zero]
  refine hsub1.trans ?_; rw [div_le_div_iff₀ (by positivity) (by positivity),
    show 8 * L * D ^ 2 * (2 : ℝ) ^ (1 + 1) = L * D ^ 2 * (2 : ℝ) ^ (1 + 4) by norm_num; ring]
  exact mul_le_mul_of_nonneg_left (storcT_opt_mul_succ_ge 1) (by positivity)

/-- Lipschitz convex `STORC` convergence bound: when `finiteSumObj f` is `G`-Lipschitz on `C`,
STORC with `D_s = D`, `T_s = ⌈2 ^ (s / 2 + 2)⌉`, and
`m_{s,t} = ⌈700 * T_s + 24 * T_s * G * (t + 1) / (L * D)⌉` achieves
`𝔼[f(x̃^S) - f(x*)] ≤ L * D ^ 2 / 2 ^ (S + 1)` for every `1 ≤ S`. -/
theorem storc_expected_sub_le_lipschitz {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    {n : ℕ} {L G : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : IsConvexSmoothFiniteSum L f g) (hG : 0 ≤ G)
    (hlip : LipschitzOnWith (Real.toNNReal G) (finiteSumObj f) C)
    {x0 xStar : E} (hx0 : x0 ∈ C) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) {S : ℕ} (hS : 1 ≤ S) :
    ∫ ω, (finiteSumObj f
        (storcRun C D L (fun _ ↦ D) storcT_opt (storcM_lip G L D) g x0 S ω) -
      finiteSumObj f xStar) ∂storcMeasure storcT_opt (storcM_lip G L D) n S ≤
      L * D ^ 2 / (2 : ℝ) ^ (S + 1) := by
  have hL := hconv.L_pos; have hn := hconv.n_pos
  rcases eq_or_lt_of_le hC.diam_nonneg with hD0 | hD_pos
  · exact storc_expected_sub_le_of_diam_zero hC hD0.symm hL.le _ _ _ f g hx0 hxStar S
  · induction S, hS using Nat.le_induction with
    | base => exact storc_lip_epoch_one hC hconv hG hD_pos hlip hx0 hxStar hmin
    | succ S _ ih =>
      have : Nonempty (StorcTape storcT_opt (storcM_lip G L D) n S) := nonempty_storcTape hn S
      rw [integral_storcMeasure_succ (Φ := fun x ↦ finiteSumObj f x - finiteSumObj f xStar)]
      exact storc_convex_opt_epoch_step hC hconv hxStar hmin (Nat.succ_pos S)
        (m := storcM_lip G L D (S + 1)) (fun k _ ↦ storcM_lip_ge hG hL hD_pos (S + 1) k)
        (storcRun C D L (fun _ ↦ D) storcT_opt (storcM_lip G L D) g x0 S)
        (fun ω₀ ↦ storcRun_mem hC L (fun _ ↦ D) storcT_opt (storcM_lip G L D) g hx0 S ω₀)
        (by rwa [integral_storcMeasure_eq_avg] at ih)

private lemma storc_sc_small_arith {L τ Ds Ts mk avg : ℝ} {k : ℕ}
    (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ L) (hTs : 0 < Ts) (hmk : 0 < mk)
    (hk2 : 2 ≤ k) (hT_bnd : ((k : ℝ) + 1) ^ 2 ≤ 128 * L / τ) (hm_ge : 5600 * Ts * L / τ ≤ mk)
    (havg : avg ≤ 3 * (8 * L ^ 2 / ((k : ℝ) + 1) ^ 2 *
        (8 / 3 * Ds ^ 2 + 16 * L * Ds ^ 2 / (τ * ((k : ℝ) - 1) * (k : ℝ))) +
      2 * L * (8 * L * Ds ^ 2 / (((k : ℝ) - 1) * (k : ℝ))) + 2 * L * (τ / 2 * Ds ^ 2))) :
    mk⁻¹ * avg ≤ L ^ 2 * Ds ^ 2 / (Ts * ((k : ℝ) + 1) ^ 2) := by
  set x := L ^ 2 * Ds ^ 2 / ((k : ℝ) + 1) ^ 2; have hx_nn : 0 ≤ x := by positivity
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have ht1b : 8 * L ^ 2 / ((k : ℝ) + 1) ^ 2 *
      (16 * L * Ds ^ 2 / (τ * ((k : ℝ) - 1) * (k : ℝ))) ≤ 64 * (L / τ) * x := by
    have h16 : 16 * L * Ds ^ 2 / (τ * ((k : ℝ) - 1) * (k : ℝ)) ≤ 8 * L * Ds ^ 2 / τ := by
      rw [mul_assoc τ, div_le_div_iff₀ (mul_pos hτ (by nlinarith)) hτ]
      nlinarith [show (2 : ℝ) ≤ ((k : ℝ) - 1) * (k : ℝ) by nlinarith,
        show 0 ≤ L * Ds ^ 2 * τ by positivity]
    exact (mul_le_mul_of_nonneg_left h16 (by positivity)).trans_eq (by dsimp [x]; ring)
  have ht3 : 2 * L * (τ / 2 * Ds ^ 2) ≤ 128 * x := by
    rw [show 2 * L * (τ / 2 * Ds ^ 2) = τ * L * Ds ^ 2 by ring,
      show 128 * x = 128 * L ^ 2 * Ds ^ 2 / ((k : ℝ) + 1) ^ 2 by dsimp [x]; ring,
      le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hT_bnd (by positivity : 0 ≤ τ * L * Ds ^ 2)).trans_eq
      (by field_simp [hτ.ne'])
  have hexp : 8 * L ^ 2 / ((k : ℝ) + 1) ^ 2 *
      (8 / 3 * Ds ^ 2 + 16 * L * Ds ^ 2 / (τ * ((k : ℝ) - 1) * (k : ℝ))) = 64 / 3 * x +
      8 * L ^ 2 / ((k : ℝ) + 1) ^ 2 * (16 * L * Ds ^ 2 / (τ * ((k : ℝ) - 1) * (k : ℝ))) := by
    dsimp [x]; ring
  have havg2 : avg ≤ 5600 * (L / τ) * x := by
    have hdiff : 664 * x ≤ 5408 * ((L / τ) * x) := by
      linarith only [mul_le_mul_of_nonneg_right ((one_le_div hτ).2 hτL) hx_nn, hx_nn]
    linarith only [havg, hexp, ht1b, two_mul_L_sub_le (L := L) (R := Ds) hk2, ht3, hdiff]
  refine (mul_le_mul_of_nonneg_left havg2 (inv_nonneg.2 hmk.le)).trans ?_
  rw [inv_mul_eq_div, div_le_div_iff₀ hmk (by positivity),
    show 5600 * (L / τ) * x * (Ts * ((k : ℝ) + 1) ^ 2) = L ^ 2 * Ds ^ 2 * (5600 * Ts * L / τ) by
      dsimp [x]; field_simp]
  exact mul_le_mul_of_nonneg_left hm_ge (by positivity)

private lemma storc_sc_small_var {Ω₀ : Type*} [Fintype Ω₀]
    {C : Set E} {D L τ Ds : ℝ} (hC : HasBoundedDiam C D) {n Ts : ℕ} {mk : ℕ → ℕ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hτL : τ ≤ L) (hD : 0 < D) (hTs : 1 ≤ Ts)
    {xStar : E} (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {s k : ℕ} (hs : 1 ≤ s) (hk2 : 2 ≤ k) (hkT : k ≤ Ts) (hmk : 1 ≤ mk k)
    (hT_bnd : ((k : ℝ) + 1) ^ 2 ≤ 128 * L / τ) (hm_ge : 5600 * (Ts : ℝ) * L / τ ≤ (mk k : ℝ))
    (hDs_lt : D * Real.sqrt (L / (τ * (2 : ℝ) ^ (s - 1))) < D)
    (hDs_sq : Ds ^ 2 = L * D ^ 2 / (τ * (2 : ℝ) ^ (s - 1)))
    (xTil : Ω₀ → E) (hxTil_mem : ∀ ω₀ : Ω₀, xTil ω₀ ∈ C)
    (hxTil_sub : 2 ≤ s → uniAvg (fun ω₀ ↦ finiteSumObj f (xTil ω₀) - finiteSumObj f xStar) ≤
      L * D ^ 2 / (2 : ℝ) ^ s)
    (hpot : (storcGammaWeight (k - 1))⁻¹ * (avg2 fun ω₀ (b : StorcEpochTape Ts mk n) ↦
        finiteSumObj f (storcInner C D L Ds Ts mk g (xTil ω₀) b (k - 1)).2 -
          finiteSumObj f xStar) + 3 * L / 2 * (avg2 fun ω₀ (b : StorcEpochTape Ts mk n) ↦
            ‖(storcInner C D L Ds Ts mk g (xTil ω₀) b (k - 1)).1 - xStar‖ ^ 2) ≤
      4 * L * Ds ^ 2)
    (hsub : avg2 (fun ω₀ (b : StorcEpochTape Ts mk n) ↦
        finiteSumObj f (storcInner C D L Ds Ts mk g (xTil ω₀) b (k - 1)).2 -
          finiteSumObj f xStar) ≤
      8 * L * Ds ^ 2 / (((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) + 1))) :
    epochStepVar C D L Ds mk g xTil (by omega) hkT ≤
      L ^ 2 * Ds ^ 2 / ((Ts : ℝ) * ((k : ℝ) + 1) ^ 2) := by
  have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have hconv := hfs.toIsConvexSmoothFiniteSum
  have : Nonempty (StorcEpochTape Ts mk n) := nonempty_storcEpochTape hn mk
  refine storc_epoch_var_of_comp_avg C D L Ds hn mk g xTil (by omega) hkT hmk ?_
  have hs2 : 2 ≤ s := by
    by_contra hlt; obtain rfl : s = 1 := by omega
    have h1 : 1 ≤ Real.sqrt (L / (τ * (2 : ℝ) ^ (1 - 1))) := by
      rw [Nat.sub_self, pow_zero, mul_one, Real.one_le_sqrt]; exact (one_le_div hτ).2 hτL
    linarith [le_mul_of_one_le_right hD.le h1]
  have hxTil_tau : uniAvg (fun ω₀ ↦ finiteSumObj f (xTil ω₀) - finiteSumObj f xStar) ≤
      τ / 2 * Ds ^ 2 := by
    have h2s : (2 : ℝ) ^ s = (2 : ℝ) ^ (s - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hs]
    refine (hxTil_sub hs2).trans_eq ?_; rw [hDs_sq, h2s]; field_simp [hτ.ne']
  have havgF_nn : 0 ≤ avg2 (fun ω₀ (b : StorcEpochTape Ts mk n) ↦
      finiteSumObj f (storcInner C D L Ds Ts mk g (xTil ω₀) b (k - 1)).2 -
        finiteSumObj f xStar) :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun ω₀ _ ↦
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun b _ ↦
        sub_nonneg.2 (hmin (storcInner_mem hC L Ds Ts mk g (hxTil_mem ω₀) b (k - 1)).2)))
  have havgX_le : avg2 (fun ω₀ (b : StorcEpochTape Ts mk n) ↦
      ‖(storcInner C D L Ds Ts mk g (xTil ω₀) b (k - 1)).1 - xStar‖ ^ 2) ≤ 8 / 3 * Ds ^ 2 := by
    have hterm_nn := mul_nonneg
      (inv_nonneg.2 (storcGammaWeight_pos (by omega : 1 ≤ k - 1)).le) havgF_nn
    have h3L : 3 * L / 2 * avg2 (fun ω₀ (b : StorcEpochTape Ts mk n) ↦
        ‖(storcInner C D L Ds Ts mk g (xTil ω₀) b (k - 1)).1 - xStar‖ ^ 2) ≤ 4 * L * Ds ^ 2 := by
      linarith only [hpot, hterm_nn]
    refine ((le_div_iff₀' (by positivity : 0 < 3 * L / 2)).2 h3L).trans_eq ?_
    field_simp [hL.ne']; ring
  have hbar_le : avg2 (fun ω₀ (b : StorcEpochTape Ts mk n) ↦
      finiteSumObj f (storcInner C D L Ds Ts mk g (xTil ω₀) b (k - 1)).2 -
        finiteSumObj f xStar) ≤ 8 * L * Ds ^ 2 / (((k : ℝ) - 1) * (k : ℝ)) := by
    refine hsub.trans_eq ?_; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hbarX_le : avg2 (fun ω₀ (b : StorcEpochTape Ts mk n) ↦
      ‖(storcInner C D L Ds Ts mk g (xTil ω₀) b (k - 1)).2 - xStar‖ ^ 2) ≤
      16 * L * Ds ^ 2 / (τ * ((k : ℝ) - 1) * (k : ℝ)) := by
    have havg_grow := uniAvg_le fun ω₀ ↦ uniAvg_le fun b ↦
      half_mul_norm_sub_sq_le_of_strongConvexOn_isMinOn hC.convex hfs.strongConvex_obj
        hconv.hasLipschitzGrad.hasFDerivAt hxStar hmin
        (storcInner_mem hC L Ds Ts mk g (hxTil_mem ω₀) b (k - 1)).2
    simp_rw [uniAvg_mul_left] at havg_grow
    refine ((le_div_iff₀' (by positivity : 0 < τ / 2)).2 (havg_grow.trans hbar_le)).trans_eq ?_
    field_simp [hτ.ne']; ring
  have havg_Xsum : avg2 (fun ω₀ (b : StorcEpochTape Ts mk n) ↦
      ‖(storcInner C D L Ds Ts mk g (xTil ω₀) b (k - 1)).1 - xStar‖ ^ 2 +
        ‖(storcInner C D L Ds Ts mk g (xTil ω₀) b (k - 1)).2 - xStar‖ ^ 2) ≤
      8 / 3 * Ds ^ 2 + 16 * L * Ds ^ 2 / (τ * ((k : ℝ) - 1) * (k : ℝ)) := by
    simp_rw [avg2, uniAvg_add]; exact add_le_add havgX_le hbarX_le
  have hpw : ∀ ω₀ b, compGradAvg C D L Ds Ts mk g (xTil ω₀) b k ≤
      3 * ((8 * L ^ 2 / ((k : ℝ) + 1) ^ 2) *
          (‖(storcInner C D L Ds Ts mk g (xTil ω₀) b (k - 1)).1 - xStar‖ ^ 2 +
           ‖(storcInner C D L Ds Ts mk g (xTil ω₀) b (k - 1)).2 - xStar‖ ^ 2) +
        (2 * L) * (finiteSumObj f (storcInner C D L Ds Ts mk g (xTil ω₀) b (k - 1)).2 -
          finiteSumObj f xStar) + (2 * L) * (finiteSumObj f (xTil ω₀) - finiteSumObj f xStar)) :=
    fun ω₀ b ↦ by
      set st := storcInner C D L Ds Ts mk g (xTil ω₀) b (k - 1)
      have hdiff : st.1 - st.2 = (st.1 - xStar) - (st.2 - xStar) := by abel
      have hdist : ‖st.1 - st.2‖ ^ 2 ≤ 2 * (‖st.1 - xStar‖ ^ 2 + ‖st.2 - xStar‖ ^ 2) := by
        rw [hdiff]; exact (norm_sub_sq_le_two_mul _ _).trans_eq (by ring)
      have hspt := storc_comp_grad_split_of_norm_sq_le hC hconv hxStar hmin (hxTil_mem ω₀) b
        (k := k) (by omega) hdist
      exact hspt.trans_eq (by ring)
  exact storc_sc_small_arith hL hτ hτL (Nat.cast_pos.2 hTs) (Nat.cast_pos.2 hmk) hk2 hT_bnd hm_ge
    (uniAvg2_combo3_le hpw (by positivity) (by positivity) (by positivity)
      havg_Xsum hbar_le hxTil_tau)

private lemma storc_sc_epoch_step {Ω₀ : Type*} [Fintype Ω₀] [Nonempty Ω₀]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L τ : ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hτL : τ ≤ L) (hD : 0 < D)
    {xStar : E} (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {s : ℕ} (hs : 1 ≤ s) (xTil : Ω₀ → E) (hxTil_mem : ∀ ω₀ : Ω₀, xTil ω₀ ∈ C)
    (hxTil_dist : uniAvg (fun ω₀ ↦ ‖xTil ω₀ - xStar‖ ^ 2) ≤ (storcD_sc L τ D s) ^ 2)
    (hxTil_sub : 2 ≤ s → uniAvg (fun ω₀ ↦ finiteSumObj f (xTil ω₀) - finiteSumObj f xStar) ≤
      L * D ^ 2 / (2 : ℝ) ^ s) :
    avg2 (fun (ω₀ : Ω₀) (batches : StorcEpochTape (storcT_sc L τ s) (storcM_sc L τ s) n) ↦
      finiteSumObj f (storcEpoch C D L (storcD_sc L τ D s) (storcT_sc L τ s)
        (storcM_sc L τ s) g (xTil ω₀) batches) - finiteSumObj f xStar) ≤
      L * D ^ 2 / (2 : ℝ) ^ (s + 1) := by
  have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have hTs := storcT_sc_pos hL hτ s; have hconv := hfs.toIsConvexSmoothFiniteSum
  have : Nonempty (StorcEpochTape (storcT_sc L τ s) (storcM_sc L τ s) n) :=
    nonempty_storcEpochTape hn (storcM_sc L τ s)
  have hm1 : ∀ k ∈ Finset.Icc 1 (storcT_sc L τ s), 1 ≤ storcM_sc L τ s k :=
    fun k _ ↦ storcM_sc_pos hL hτ s k
  have hvar : ∀ k : ℕ, ∀ hk1 : 1 ≤ k, ∀ hkT : k ≤ storcT_sc L τ s,
      epochStepVar C D L (storcD_sc L τ D s) (storcM_sc L τ s) g xTil hk1 hkT ≤
        L ^ 2 * (storcD_sc L τ D s) ^ 2 / ((storcT_sc L τ s : ℝ) * ((k : ℝ) + 1) ^ 2) := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk1 hkT; have hmk := hm1 k (Finset.mem_Icc.2 ⟨hk1, hkT⟩)
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · exact (storc_epoch_var_one C D L (storcD_sc L τ D s) hn (storcM_sc L τ s)
          g xTil hTs hmk).trans_eq (by simp only [Nat.cast_one])
      · have hih : ∀ j : ℕ, ∀ hj1 : 1 ≤ j, ∀ _hjT : j ≤ storcT_sc L τ s, j ≤ k - 1 →
            epochStepVar C D L (storcD_sc L τ D s) (storcM_sc L τ s) g xTil hj1 (by omega) ≤
              L ^ 2 * (storcD_sc L τ D s) ^ 2 / ((storcT_sc L τ s : ℝ) * ((j : ℝ) + 1) ^ 2) :=
          fun j hj1 _ hjt ↦ ih j (by omega) hj1 (by omega)
        have hT_bnd : ((k : ℝ) + 1) ^ 2 ≤ 128 * L / τ :=
          (pow_le_pow_left₀ (by positivity)
            (by linarith [Nat.cast_le (α := ℝ).2 hkT]) 2).trans (storcT_sc_add_one_sq_le hτ hτL s)
        have hm_ge : 5600 * (storcT_sc L τ s : ℝ) * L / τ ≤ (storcM_sc L τ s k : ℝ) := by
          rw [storcM_sc_def]; exact Nat.le_ceil _
        rcases lt_or_ge (D * Real.sqrt (L / (τ * (2 : ℝ) ^ (s - 1)))) D with hDs_lt | hDs_ge
        · have hDs_sq : (storcD_sc L τ D s) ^ 2 = L * D ^ 2 / (τ * (2 : ℝ) ^ (s - 1)) := by
            rw [storcD_sc_apply, min_eq_right hDs_lt.le, mul_pow, Real.sq_sqrt (by positivity)]
            ring
          exact storc_sc_small_var hC hfs hτL hD hTs hxStar hmin hs hk2 hkT hmk hT_bnd hm_ge
            hDs_lt hDs_sq xTil hxTil_mem hxTil_sub
            (storcEpoch_potential_le hC hconv hxStar hTs hm1 xTil hxTil_mem hxTil_dist
              (by omega) (by omega : k - 1 ≤ storcT_sc L τ s) hih)
            (storcEpoch_sub_le hC hconv hxStar hTs hm1 xTil hxTil_mem hxTil_dist
              (by omega) (by omega : k - 1 ≤ storcT_sc L τ s) hih)
        · have hDsD : storcD_sc L τ D s = D := by rw [storcD_sc_apply]; exact min_eq_left hDs_ge
          have h1 : (storcT_sc L τ s : ℝ) * ((k : ℝ) + 1) ^ 2 ≤
              128 * ((storcT_sc L τ s : ℝ) * L / τ) :=
            (mul_le_mul_of_nonneg_left hT_bnd (Nat.cast_nonneg _)).trans_eq (by ring)
          have hm' : 5600 * ((storcT_sc L τ s : ℝ) * L / τ) ≤ (storcM_sc L τ s k : ℝ) :=
            hm_ge.trans_eq' (by ring)
          rw [hDsD]; exact storc_epoch_var_diam_of_le hC hconv xTil hxTil_mem hk1 hkT hmk
            (by linarith only [h1, show 0 ≤ (storcT_sc L τ s : ℝ) * L / τ by positivity, hm'])
  have hsub := storcEpoch_sub_le hC hconv hxStar hTs hm1 xTil hxTil_mem hxTil_dist hTs le_rfl
    (fun k hk1 hkT _ ↦ hvar k hk1 hkT)
  simp_rw [storcEpoch_def]; refine hsub.trans ?_
  have hTs_mul : 32 * L / τ ≤ (storcT_sc L τ s : ℝ) * ((storcT_sc L τ s : ℝ) + 1) :=
    (storcT_sc_sq_ge hL hτ s).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (storcT_sc L τ s)])
  have h1 : 8 * L * (storcD_sc L τ D s) ^ 2 / ((storcT_sc L τ s : ℝ) *
      ((storcT_sc L τ s : ℝ) + 1)) ≤ τ / 4 * (storcD_sc L τ D s) ^ 2 := by
    rw [div_le_iff₀ (by positivity), show 8 * L * (storcD_sc L τ D s) ^ 2 =
      (τ / 4 * (storcD_sc L τ D s) ^ 2) * (32 * L / τ) by field_simp [hτ.ne']; ring]
    exact mul_le_mul_of_nonneg_left hTs_mul (by positivity)
  refine h1.trans ((mul_le_mul_of_nonneg_left (storcD_sc_sq_le hL.le hτ hD.le s)
    (by positivity : 0 ≤ τ / 4)).trans_eq ?_)
  rw [show s + 1 = (s - 1) + 2 by omega, pow_add]; field_simp [hτ.ne']; ring

private lemma storc_sc_succ_dist_le {Ω₀ : Type*} [Fintype Ω₀] [Nonempty Ω₀]
    {C : Set E} {D L τ : ℝ} (hC : HasBoundedDiam C D) {n : ℕ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} (hfs : IsStronglyConvexSmoothFiniteSum L τ f g)
    {xStar : E} (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    (S : ℕ) (xTil : Ω₀ → E) (hxMem : ∀ ω₀, xTil ω₀ ∈ C)
    (hsub : uniAvg (fun ω₀ ↦ finiteSumObj f (xTil ω₀) - finiteSumObj f xStar) ≤
      L * D ^ 2 / (2 : ℝ) ^ (S + 1)) :
    uniAvg (fun ω₀ ↦ ‖xTil ω₀ - xStar‖ ^ 2) ≤ (storcD_sc L τ D (S + 1)) ^ 2 := by
  have hL := hfs.L_pos; have hτ := hfs.τ_pos
  rcases lt_or_ge (D * Real.sqrt (L / (τ * (2 : ℝ) ^ ((S + 1) - 1)))) D with hDs_lt | hDs_ge
  · have havg := uniAvg_le fun ω₀ ↦ half_mul_norm_sub_sq_le_of_strongConvexOn_isMinOn
      hC.convex hfs.strongConvex_obj hfs.hasLipschitzGrad.hasFDerivAt hxStar hmin (hxMem ω₀)
    simp_rw [uniAvg_mul_left] at havg
    refine ((le_div_iff₀' (by positivity : 0 < τ / 2)).2 (havg.trans hsub)).trans_eq ?_
    rw [storcD_sc_apply, min_eq_right hDs_lt.le, Nat.add_sub_cancel, mul_pow,
      Real.sq_sqrt (by positivity), pow_succ]; field_simp [hτ.ne']; ring
  · rw [storcD_sc_apply, min_eq_left hDs_ge]
    exact (uniAvg_le fun ω₀ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (hC.norm_sub_le (hxMem ω₀) hxStar) 2).trans_eq (uniAvg_const _)

/-- Strongly convex `STORC` convergence bound (with repaired radius `storcD_sc`): when
`finiteSumObj f` is `τ`-strongly convex, `STORC` with
`D_s = min D (D * √(L / (τ * 2 ^ (s - 1))))`, `T_s = ⌈√(32 * L / τ)⌉`, and
`m_{s,t} = ⌈5600 * T_s * L / τ⌉` achieves `𝔼[f(x̃^S) - f(x*)] ≤ L * D ^ 2 / 2 ^ (S + 1)` for
every `1 ≤ S`. -/
theorem storc_expected_sub_le_stronglyConvex {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    {n : ℕ} {L τ : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g)
    {x0 xStar : E} (hx0 : x0 ∈ C) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) {S : ℕ} (hS : 1 ≤ S) :
    ∫ ω, (finiteSumObj f
        (storcRun C D L (storcD_sc L τ D) (storcT_sc L τ) (storcM_sc L τ) g x0 S ω) -
      finiteSumObj f xStar) ∂storcMeasure (storcT_sc L τ) (storcM_sc L τ) n S ≤
      L * D ^ 2 / (2 : ℝ) ^ (S + 1) := by
  have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  rcases subsingleton_or_nontrivial E with hsub | _
  · rw [integral_storcMeasure_eq_avg]
    simp_rw [show ∀ ω : StorcTape (storcT_sc L τ) (storcM_sc L τ) n S, finiteSumObj f
        (storcRun C D L (storcD_sc L τ D) (storcT_sc L τ) (storcM_sc L τ) g x0 S ω) -
        finiteSumObj f xStar = 0 from fun ω ↦ by
      rw [Subsingleton.elim (storcRun _ _ _ _ _ _ _ _ _ _) xStar, sub_self],
      Finset.sum_const_zero, mul_zero]; positivity
  · have hτL : τ ≤ L := hfs.strongConvex_obj.le_of_hasLipschitzGrad hfs.hasLipschitzGrad
    rcases eq_or_lt_of_le hC.diam_nonneg with hD0 | hD_pos
    · exact storc_expected_sub_le_of_diam_zero hC hD0.symm hL.le _ _ _ f g hx0 hxStar S
    · induction S, hS using Nat.le_induction with
      | base =>
        have : Nonempty (StorcTape (storcT_sc L τ) (storcM_sc L τ) n 0) := nonempty_storcTape hn 0
        rw [integral_storcMeasure_succ (Φ := fun x ↦ finiteSumObj f x - finiteSumObj f xStar)]
        refine storc_sc_epoch_step hC hfs hτL hD_pos hxStar hmin le_rfl _
          (fun ω₀ ↦ storcRun_mem hC L (storcD_sc L τ D) (storcT_sc L τ) (storcM_sc L τ) g hx0 0
            ω₀) ?_ (fun h ↦ by omega)
        simp_rw [storcRun_zero]; rw [uniAvg_const, storcD_sc_one hτ hτL hD_pos.le]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC.norm_sub_le hx0 hxStar) 2
      | succ S _ ih =>
        have : Nonempty (StorcTape (storcT_sc L τ) (storcM_sc L τ) n S) := nonempty_storcTape hn S
        have ih' : uniAvg (fun ω₀ ↦ finiteSumObj f (storcRun C D L (storcD_sc L τ D)
            (storcT_sc L τ) (storcM_sc L τ) g x0 S ω₀) - finiteSumObj f xStar) ≤
            L * D ^ 2 / (2 : ℝ) ^ (S + 1) := by rwa [integral_storcMeasure_eq_avg] at ih
        have hmem : ∀ ω₀, storcRun C D L (storcD_sc L τ D) (storcT_sc L τ) (storcM_sc L τ)
            g x0 S ω₀ ∈ C := fun ω₀ ↦ storcRun_mem hC L _ _ _ g hx0 S ω₀
        rw [integral_storcMeasure_succ (Φ := fun x ↦ finiteSumObj f x - finiteSumObj f xStar)]
        exact storc_sc_epoch_step hC hfs hτL hD_pos hxStar hmin (Nat.succ_pos S) _ hmem
          (storc_sc_succ_dist_le hC hfs hxStar hmin S _ hmem ih') (fun _ ↦ ih')

end ConvergenceTheorems

end Papers.arxiv_2109_08858
