module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. D. Cong, "Semigroup property of
   fractional differential operators and its applications", arXiv:2107.08914,
   https://arxiv.org/abs/2107.08914. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08914.Defs
public import Papers.arxiv_2107_08914.CaputoSemigroup
public import Papers.arxiv_2107_08914.VolterraExistence

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Finset.Sort

/-!
# Reduction and Existence–Uniqueness for Multi-Term Caputo Systems

Formalizes Section 4 (`\label{sec.applications}`) of N. D. Cong (`arXiv:2107.08914`):
`IsMultiTermCaputoSol`, single-term and multi-order reductions (Theorem 13, Corollary 14,
Theorem 15), infinite-interval `[a, ∞)` and commensurate extensions (Remark 16(i)–(ii)),
general Lipschitz existence–uniqueness (Theorem 17), and Formalization Notes counterexamples and
repairs for Theorems 13, 15, and 17.
-/

public section

namespace Papers.arxiv_2107_08914

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Multi-Term Caputo Initial Value Problem Predicate -/

/-- Continuous solution predicate for the multi-term Caputo initial value problem on `[a, b]`. -/
def IsMultiTermCaputoSol {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ℝ) (a b : ℝ)
    (f : ℝ → (Fin k → ℝ) → ℝ) (x₀ : ℕ → ℝ) (x : ℝ → ℝ) : Prop :=
  IsContCaputoDiffOn (α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) a b x ∧ (∀ j < Nat.ceil (α ⟨k - 1,
    Nat.sub_lt hk zero_lt_one⟩), iteratedDerivWithin j x (Icc a b) a = x₀ j) ∧ ∀ t ∈ Icc a b,
    caputoDerivWithin (α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) a b x t = f t (fun j ↦ if j.1 = 0
    then x t else caputoDerivWithin (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a b x t)

/-- Definitional unfolding of `IsMultiTermCaputoSol`. -/
lemma isMultiTermCaputoSol_def {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ℝ) (a b : ℝ)
    (f : ℝ → (Fin k → ℝ) → ℝ) (x₀ : ℕ → ℝ) (x : ℝ → ℝ) :
    IsMultiTermCaputoSol hk α a b f x₀ x = (IsContCaputoDiffOn (α ⟨k - 1,
      Nat.sub_lt hk zero_lt_one⟩) a b x ∧ (∀ j < Nat.ceil (α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩),
      iteratedDerivWithin j x (Icc a b) a = x₀ j) ∧ ∀ t ∈ Icc a b, caputoDerivWithin
      (α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) a b x t = f t (fun j ↦ if j.1 = 0 then x t else
      caputoDerivWithin (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a b x t)) := by rfl

/-- Unfolding equivalence for `IsMultiTermCaputoSol`. -/
@[simp, grind =] theorem isMultiTermCaputoSol_iff {k : ℕ} {hk : 1 ≤ k} {α : Fin k → ℝ}
    {a b : ℝ} {f : ℝ → (Fin k → ℝ) → ℝ} {x₀ : ℕ → ℝ} {x : ℝ → ℝ} :
    IsMultiTermCaputoSol hk α a b f x₀ x ↔ IsContCaputoDiffOn (α ⟨k - 1,
      Nat.sub_lt hk zero_lt_one⟩) a b x ∧ (∀ j < Nat.ceil (α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩),
      iteratedDerivWithin j x (Icc a b) a = x₀ j) ∧ ∀ t ∈ Icc a b, caputoDerivWithin
      (α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) a b x t = f t (fun j ↦ if j.1 = 0 then x t else
      caputoDerivWithin (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a b x t) := Iff.rfl

section Projections
variable {k : ℕ} {hk : 1 ≤ k} {α : Fin k → ℝ} {a b : ℝ}
  {f : ℝ → (Fin k → ℝ) → ℝ} {x₀ : ℕ → ℝ} {x : ℝ → ℝ}

/-- Top-order continuous Caputo differentiability of `IsMultiTermCaputoSol`. -/
theorem IsMultiTermCaputoSol.isContCaputoDiffOn (hx : IsMultiTermCaputoSol hk α a b f x₀ x) :
    IsContCaputoDiffOn (α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) a b x := hx.1

/-- Classical initial derivative values of `IsMultiTermCaputoSol`. -/
theorem IsMultiTermCaputoSol.iteratedDerivWithin_eq (hx : IsMultiTermCaputoSol hk α a b f x₀ x)
    {j : ℕ} (hj : j < Nat.ceil (α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)) :
    iteratedDerivWithin j x (Icc a b) a = x₀ j := hx.2.1 j hj

/-- Pointwise differential equation satisfied by `IsMultiTermCaputoSol`. -/
theorem IsMultiTermCaputoSol.caputoDerivWithin_eq (hx : IsMultiTermCaputoSol hk α a b f x₀ x)
    {t : ℝ} (ht : t ∈ Icc a b) : caputoDerivWithin (α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) a b x
      t = f t (fun j ↦ if j.1 = 0 then x t else caputoDerivWithin
      (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a b x t) := hx.2.2 t ht

/-- Continuity on `[a, b]` of any solution satisfying `IsMultiTermCaputoSol`. -/
theorem IsMultiTermCaputoSol.continuousOn (hx : IsMultiTermCaputoSol hk α a b f x₀ x) :
    ContinuousOn x (Icc a b) := hx.isContCaputoDiffOn.continuousOn

end Projections

/-! ### 2. Shared Arithmetic and Pullback Helpers -/

private lemma ord_pos {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ} (h0 : 0 < α ⟨0, hk⟩)
    (hm : StrictMono α) (j : Fin k) : 0 < α j :=
  lt_of_lt_of_le h0 (hm.monotone (by simp [Fin.le_def]))

private lemma ceil_succ_div_eq_floor_div_add_one {j M : ℕ} (hM : 0 < M) :
    Nat.ceil ((j : ℝ) * (1 / (M : ℝ)) + 1 / (M : ℝ)) =
      Nat.floor ((j : ℝ) * (1 / (M : ℝ))) + 1 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hpos : (0 : ℝ) < 1 / (M : ℝ) := div_pos one_pos hM_pos; let q := j / M
  have h1 : (q : ℝ) ≤ (j : ℝ) * (1 / (M : ℝ)) := by
    rw [mul_one_div, le_div_iff₀ hM_pos]; exact_mod_cast (mul_comm q M ▸ Nat.mul_div_le j M)
  have h2 : (j : ℝ) * (1 / (M : ℝ)) + 1 / (M : ℝ) ≤ (q : ℝ) + 1 := by
    rw [show (j : ℝ) * (1 / (M : ℝ)) + 1 / (M : ℝ) = ((j : ℝ) + 1) / M by ring,
      div_le_iff₀ hM_pos]
    have hd : M * q + j % M = j := Nat.div_add_mod j M; have hm := Nat.mod_lt j hM
    exact_mod_cast (show j + 1 ≤ (q + 1) * M by rw [Nat.add_mul, one_mul, mul_comm q M]; omega)
  rw [(Nat.floor_eq_iff (by positivity)).mpr ⟨h1, by linarith⟩,
    Nat.ceil_eq_iff (Nat.succ_ne_zero q)]; push_cast; exact ⟨by linarith, h2⟩

private lemma ceil_add_eq_floor_add_one {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (hnoint : ∀ m : ℕ, ¬ (u < (m : ℝ) ∧ (m : ℝ) < v)) : Nat.ceil v = Nat.floor u + 1 := by
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]; push_cast
  refine ⟨by linarith [Nat.floor_le hu.le], Classical.byContradiction fun hgt ↦ hnoint
    (Nat.floor u + 1) ⟨by push_cast; exact Nat.lt_floor_add_one u,
      by exact_mod_cast not_le.mp hgt⟩⟩

private lemma shiftSysRHS_cont_lip {k N : ℕ} {a b : ℝ} {f : ℝ → (Fin k → ℝ) → ℝ}
    (hf_c : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_l : ∃ L : ℝ, ∀ t ∈ Icc a b, ∀ y z : Fin k → ℝ, |f t y - f t z| ≤ L * ‖y - z‖)
    (mask : Fin k → Bool) (idx : Fin k → Fin N) (F : ℝ → (Fin N → ℝ) → Fin N → ℝ)
    (hF : ∀ t y j, F t y j = if hj : j.1 + 1 < N then y ⟨j.1 + 1, hj⟩
      else f t (fun i ↦ if mask i then y (idx i) else 0)) :
    ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ) ∧
      ∃ L' : ℝ, ∀ t ∈ Icc a b, ∀ u v : Fin N → ℝ, ‖F t u - F t v‖ ≤ L' * ‖u - v‖ := by
  let P : (Fin N → ℝ) → Fin k → ℝ := fun y i ↦ if mask i then y (idx i) else 0
  have hP : Continuous P := continuous_pi fun i ↦ by dsimp [P]; split_ifs <;> fun_prop
  refine ⟨continuousOn_pi.mpr fun j ↦ ?_, let ⟨L₀, hL₀⟩ := hf_l; ⟨max L₀ 1, fun t ht u v ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_⟩⟩
  · dsimp only [Function.uncurry]; by_cases hj : j.1 + 1 < N
    · exact ((continuous_apply (⟨j.1 + 1, hj⟩ : Fin N)).comp
        continuous_snd).continuousOn.congr fun _ _ ↦ by simp [hF, hj]
    · exact (hf_c.comp (s := Icc a b ×ˢ univ) (continuous_id.prodMap hP).continuousOn
        fun _ hp ↦ ⟨hp.1, mem_univ _⟩).congr fun _ _ ↦ by simp [P, hF, hj, Prod.map]
  · by_cases hj : j.1 + 1 < N
    · simpa [hF, hj] using (norm_le_pi_norm (u - v) ⟨j.1 + 1, hj⟩).trans
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_right L₀ 1))
    · have hb : ‖P u - P v‖ ≤ ‖u - v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
        cases hmi : mask i <;>
          [simp [P, hmi]; exact (norm_le_pi_norm (u - v) (idx i)).trans_eq' (by simp [P, hmi])]
      simpa [P, hF, hj, Real.norm_eq_abs] using (hL₀ t ht (P u) (P v)).trans
        (mul_le_mul (le_max_left L₀ 1) hb (norm_nonneg _) (by positivity))

private lemma multiTerm_natCast_left {k : ℕ} {hk : 1 ≤ k} {α : Fin k → ℝ} {a b : ℝ} (hab : a < b)
    {f : ℝ → (Fin k → ℝ) → ℝ} {x₀ : ℕ → ℝ} {x : ℝ → ℝ} (hx : IsMultiTermCaputoSol hk α a b f x₀ x)
    {l : ℕ} (hl : (l : ℝ) < α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) :
    caputoDerivWithin (l : ℝ) a b x a = x₀ l := by
  have hlt := Nat.lt_ceil.mpr hl
  rw [caputoDerivWithin_natCast hab ⟨le_rfl, hab.le⟩ x (hx.isContCaputoDiffOn.contDiffOn.of_le
    (Nat.cast_le.mpr (by omega))), hx.iteratedDerivWithin_eq hlt]

private lemma caputo_natCast_smooth {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : caputoDerivWithin (n : ℝ) 0 1 g t = iteratedDeriv n g t := by
  rw [caputoDerivWithin_natCast zero_lt_one ht _ (hg.contDiffOn.of_le (by simp)),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg.contDiffAt.of_le (by simp)) ht]

/-! ### 3. Single-Term Reduction (`thm.reduce`) and Counterexample -/

/-- Repaired RHS of the reduced $N$-dimensional single-term Caputo system (`eqn.reduction3`). -/
noncomputable def singleTermRHS {k N : ℕ} (M : ℕ) (α : Fin k → ℝ) (f : ℝ → (Fin k → ℝ) → ℝ)
    (t : ℝ) (y : Fin N → ℝ) (j : Fin N) : ℝ := if hj : j.1 + 1 < N then y ⟨j.1 + 1, hj⟩ else
  f t (fun i ↦ if i.1 = 0 then if h0 : 0 < N then y ⟨0, h0⟩ else 0 else if hidx :
    Nat.floor ((M : ℝ) * α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩) < N then y ⟨Nat.floor
      ((M : ℝ) * α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩), hidx⟩ else 0)

/-- Definitional unfolding of `singleTermRHS`. -/
lemma singleTermRHS_def {k N : ℕ} (M : ℕ) (α : Fin k → ℝ) (f : ℝ → (Fin k → ℝ) → ℝ) :
    singleTermRHS (N := N) M α f = fun t y j ↦ if hj : j.1 + 1 < N then y ⟨j.1 + 1, hj⟩ else
      f t (fun i ↦ if i.1 = 0 then if h0 : 0 < N then y ⟨0, h0⟩ else 0 else if hidx :
        Nat.floor ((M : ℝ) * α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩) < N then y ⟨Nat.floor
          ((M : ℝ) * α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩), hidx⟩ else 0) := by rfl

/-- Pointwise evaluation lemma for `singleTermRHS`. -/
@[simp, grind =] theorem singleTermRHS_apply {k N : ℕ} (M : ℕ) (α : Fin k → ℝ)
    (f : ℝ → (Fin k → ℝ) → ℝ) (t : ℝ) (y : Fin N → ℝ) (j : Fin N) :
    singleTermRHS M α f t y j = if hj : j.1 + 1 < N then y ⟨j.1 + 1, hj⟩ else f t (fun i ↦
      if i.1 = 0 then if h0 : 0 < N then y ⟨0, h0⟩ else 0 else if hidx :
        Nat.floor ((M : ℝ) * α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩) < N then y ⟨Nat.floor
          ((M : ℝ) * α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩), hidx⟩ else 0) := by rfl

/-- Initial vector for the reduced single-term Caputo system (`eqn.reduction4`). -/
def singleTermInit (N M : ℕ) (x₀ : ℕ → ℝ) (j : Fin N) : ℝ :=
  if M ∣ j.1 then x₀ (j.1 / M) else 0

/-- Definitional unfolding of `singleTermInit`. -/
lemma singleTermInit_def (N M : ℕ) (x₀ : ℕ → ℝ) :
    singleTermInit N M x₀ = fun j ↦ if M ∣ j.1 then x₀ (j.1 / M) else 0 := by rfl

/-- Component evaluation lemma for `singleTermInit`. -/
@[simp, grind =] theorem singleTermInit_apply (N M : ℕ) (x₀ : ℕ → ℝ) (j : Fin N) :
    singleTermInit N M x₀ j = if M ∣ j.1 then x₀ (j.1 / M) else 0 := by rfl

private lemma singleTermDim_pos {k N M : ℕ} (hk : 1 ≤ k) (hM : 0 < M) {α : Fin k → ℝ}
    (hα0 : 0 < α ⟨0, hk⟩) (hα_mono : StrictMono α)
    (hN : (N : ℝ) = (M : ℝ) * α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) : 0 < N :=
  Nat.cast_pos.mp (hN ▸ mul_pos (Nat.cast_pos.mpr hM) (ord_pos hk hα0 hα_mono _))

/-- Common denominator $M > 0$ with $\alpha_j = p_j / M$ ($p_j \ge 1$) for rational $\alpha$. -/
theorem exists_common_denom_of_rat {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα0 : 0 < α ⟨0, hk⟩) (hα_mono : StrictMono α)
    (hα_rat : ∀ j : Fin k, ∃ q : ℚ, α j = (q : ℝ)) :
    ∃ M N : ℕ, 0 < M ∧ (∀ j : Fin k, ∃ p : ℕ, 1 ≤ p ∧ α j = (p : ℝ) / (M : ℝ)) ∧
      (N : ℝ) = (M : ℝ) * α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by
  choose q hq using hα_rat; let M : ℕ := Finset.univ.lcm fun j : Fin k ↦ (q j).den
  have hM : M ≠ 0 := fun h0 ↦ let ⟨j, _, hj⟩ := Finset.lcm_eq_zero_iff.mp h0; (q j).den_nz hj
  have hdiv (j : Fin k) : ∃ p : ℕ, 1 ≤ p ∧ α j = (p : ℝ) / (M : ℝ) := by
    have hn : 0 < (q j).num := Rat.num_pos.mpr (by exact_mod_cast hq j ▸ ord_pos hk hα0 hα_mono j)
    obtain ⟨c, hc⟩ := Finset.dvd_lcm (f := fun i : Fin k ↦ (q i).den) (Finset.mem_univ j)
    have hcp : 0 < c := Nat.pos_of_ne_zero fun h ↦ hM (by rw [h, mul_zero] at hc; exact hc)
    refine ⟨(q j).num.toNat * c, Nat.mul_pos (Int.lt_toNat.mpr hn) hcp, ?_⟩
    rw [hq j, Rat.cast_def]; push_cast
    rw [show ((q j).num.toNat : ℝ) = (q j).num by exact_mod_cast Int.toNat_of_nonneg hn.le,
      show (M : ℝ) = ((q j).den : ℝ) * c by exact_mod_cast hc]
    field_simp [Nat.cast_ne_zero.mpr (q j).den_nz, Nat.cast_ne_zero.mpr hcp.ne']
  obtain ⟨N, _, hN⟩ := hdiv ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  exact ⟨M, N, Nat.pos_of_ne_zero hM, hdiv, by rw [hN]; field_simp [Nat.cast_ne_zero.mpr hM]⟩

private lemma singleTermRHS_eval_last {k N M : ℕ} (hk : 1 ≤ k) (hM : 0 < M) {α : Fin k → ℝ}
    (hα_mono : StrictMono α) (hM_div : ∀ j : Fin k, ∃ p : ℕ, α j = (p : ℝ) / (M : ℝ))
    (hN_eq : (N : ℝ) = (M : ℝ) * α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
    {f : ℝ → (Fin k → ℝ) → ℝ} {a b t : ℝ} {x : ℝ → ℝ} {w : Fin N → ℝ} {j : Fin N}
    (hj : ¬ j.1 + 1 < N)
    (hwp : ∀ p (hp : p < N), w ⟨p, hp⟩ = caputoDerivWithin ((p : ℝ) * (1 / (M : ℝ))) a b x t) :
    singleTermRHS M α f t w j = f t (fun i ↦ if i.1 = 0 then x t
      else caputoDerivWithin (α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩) a b x t) := by
  rw [singleTermRHS_apply, dite_eq_right_of_eq_false (eq_false hj)]; congr 1; ext i
  by_cases hi0 : i.1 = 0; · simp [hi0, j.pos, hwp 0 j.pos]
  · obtain ⟨p, hp⟩ := hM_div ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩
    have hpe : (M : ℝ) * α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩ = p := by
      rw [hp]; field_simp [Nat.cast_ne_zero.mpr hM.ne']
    have hpl : p < N := Nat.cast_lt.mp <| by
      rw [← hpe, hN_eq]; exact mul_lt_mul_of_pos_left
        (hα_mono (by simp only [Fin.lt_def]; have := i.2; omega)) (Nat.cast_pos.mpr hM)
    simp only [hi0, ↓reduceIte, hpe, Nat.floor_natCast, dite_eq_left_of_eq_true (eq_true hpl),
      hwp p hpl, show (p : ℝ) * (1 / (M : ℝ)) = α ⟨i.1 - 1, _⟩ by rw [hp]; ring]

private lemma singleTerm_succ_step {k N M j : ℕ} (hM : 0 < M) (hj : j < N) {a b : ℝ}
    (hab : a < b) {α : Fin k → ℝ} {f : ℝ → (Fin k → ℝ) → ℝ} {x₀ : ℕ → ℝ} {X : ℝ → Fin N → ℝ}
    {x : ℝ → ℝ} (hX : IsMultiOrderCaputoSol (fun _ : Fin N ↦ 1 / (M : ℝ)) a b
      (singleTermRHS M α f) (singleTermInit N M x₀) X)
    (ih_cap : IsContCaputoDiffOn ((j : ℝ) * (1 / (M : ℝ))) a b x)
    (ih_eq : ∀ t ∈ Icc a b, caputoDerivWithin ((j : ℝ) * (1 / (M : ℝ))) a b x t = X t ⟨j, hj⟩) :
    IsContCaputoDiffOn (((j + 1 : ℕ) : ℝ) * (1 / (M : ℝ))) a b x ∧
      ∀ t ∈ Icc a b, caputoDerivWithin (((j + 1 : ℕ) : ℝ) * (1 / (M : ℝ))) a b x t =
        singleTermRHS M α f t (X t) ⟨j, hj⟩ := by
  let γ : ℝ := 1 / (M : ℝ); rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · have h0 t (_ : t ∈ Icc a b) : X t ⟨0, hj⟩ = x t := by simpa using (ih_eq t ‹_›).symm
    rw [zero_add, Nat.cast_one, one_mul]; exact ⟨(hX.isContCaputoDiffOn ⟨0, hj⟩).congr hab h0,
      fun t ht ↦ by rw [caputoDerivWithin_congr hab ht fun s hs ↦ (h0 s hs).symm,
        hX.caputoDerivWithin_eq ht ⟨0, hj⟩]⟩
  · obtain ⟨hc, he⟩ := thm_Cap3_part2 (by positivity) (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast hM) (by positivity))
      (ceil_succ_div_eq_floor_div_add_one hM) hab ih_cap
      ((hX.isContCaputoDiffOn ⟨j, hj⟩).congr hab fun t ht ↦ (ih_eq t ht).symm) fun hnn ↦ by
        rw [ih_eq a ⟨le_rfl, hab.le⟩, congrFun hX.at_left ⟨j, hj⟩, singleTermInit_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h fun ⟨q, hq⟩ ↦ hnn q (by
            dsimp at hq; rw [hq]; push_cast; field_simp [Nat.cast_ne_zero.mpr hM.ne'])]
    have hord : ((j + 1 : ℕ) : ℝ) * γ = (j : ℝ) * γ + γ := by push_cast; ring
    exact ⟨hord ▸ hc, fun t ht ↦ by
      rw [hord, ← he t ht, caputoDerivWithin_congr hab ht ih_eq, hX.caputoDerivWithin_eq ht _]⟩

/-- Forward direction (`thm.reduce`, item 1): $X$ solves reduced system $\implies x = X_0$. -/
theorem thm_reduce_forward {k N M : ℕ} (hk : 1 ≤ k) (hM : 0 < M) {α : Fin k → ℝ}
    (hα0_pos : 0 < α ⟨0, hk⟩) (_hα0_le : α ⟨0, hk⟩ ≤ 1) (hα_mono : StrictMono α)
    (_hα_step : ∀ (j : ℕ) (hj : j + 1 < k), α ⟨j + 1, hj⟩ - α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1)
    (hM_div : ∀ j : Fin k, ∃ p : ℕ, α j = (p : ℝ) / (M : ℝ))
    (hN_eq : (N : ℝ) = (M : ℝ) * α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
    {a b : ℝ} (hab : a < b) {f : ℝ → (Fin k → ℝ) → ℝ} {x₀ : ℕ → ℝ} {X : ℝ → Fin N → ℝ}
    (hX : IsMultiOrderCaputoSol (fun _ : Fin N ↦ 1 / (M : ℝ)) a b
      (singleTermRHS M α f) (singleTermInit N M x₀) X) :
    IsMultiTermCaputoSol hk α a b f x₀ (fun t ↦ X t ⟨0, Nat.cast_pos.mp
      (hN_eq ▸ mul_pos (Nat.cast_pos.mpr hM)
        (hα0_pos.trans_le (hα_mono.monotone (Fin.le_def.mpr (Nat.zero_le _)))))⟩) := by
  have hN_pos := singleTermDim_pos hk hM hα0_pos hα_mono hN_eq
  let γ : ℝ := 1 / (M : ℝ); let x : ℝ → ℝ := fun t ↦ X t ⟨0, hN_pos⟩
  have hind : ∀ j (hj : j < N), IsContCaputoDiffOn ((j : ℝ) * γ) a b x ∧
      ∀ t ∈ Icc a b, caputoDerivWithin ((j : ℝ) * γ) a b x t = X t ⟨j, hj⟩ := fun j ↦ by
    induction j with
    | zero => exact fun hj ↦ ⟨by
        rw [Nat.cast_zero, zero_mul, isContCaputoDiffOn_zero_iff]
        exact (hX.isContCaputoDiffOn ⟨0, hj⟩).continuousOn, fun t _ ↦ by simp [x]⟩
    | succ j ih => exact fun hj1 ↦ let ⟨ic, ie⟩ := ih (Nat.lt_of_succ_lt hj1)
      let ⟨hc, he⟩ := singleTerm_succ_step hM (Nat.lt_of_succ_lt hj1) hab hX ic ie
      ⟨hc, fun t ht ↦ by simpa [γ, singleTermRHS_apply, hj1] using he t ht⟩
  have hα_top : α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = (N : ℝ) * γ := by
    dsimp only [γ]; rw [hN_eq]; field_simp [Nat.cast_ne_zero.mpr hM.ne']
  obtain ⟨htop_cap, htop_eq⟩ := singleTerm_succ_step hM (Nat.sub_lt hN_pos zero_lt_one) hab hX
    (hind _ (Nat.sub_lt hN_pos zero_lt_one)).1 (hind _ (Nat.sub_lt hN_pos zero_lt_one)).2
  rw [show (N - 1 + 1 : ℕ) = N from Nat.sub_add_cancel hN_pos, ← hα_top] at htop_cap htop_eq
  refine isMultiTermCaputoSol_iff.mpr ⟨htop_cap, fun l hl ↦ ?_, fun t ht ↦ ?_⟩
  · have hlM : l * M < N := Nat.cast_lt.mp <| by
      rw [hN_eq, Nat.cast_mul, mul_comm (l : ℝ) M]
      exact mul_lt_mul_of_pos_left (Nat.lt_ceil.mp hl) (Nat.cast_pos.mpr hM)
    rw [← caputoDerivWithin_natCast hab ⟨le_rfl, hab.le⟩ x (htop_cap.contDiffOn.of_le
      (Nat.cast_le.mpr (by omega))), ← show ((l * M : ℕ) : ℝ) * γ = l by
      dsimp only [γ]; push_cast; field_simp [Nat.cast_ne_zero.mpr hM.ne'], (hind (l * M) hlM).2
      a ⟨le_rfl, hab.le⟩, congrFun hX.at_left ⟨l * M, hlM⟩, singleTermInit_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_left M l) h, Nat.mul_div_cancel l hM]
  · rw [htop_eq t ht]; exact singleTermRHS_eval_last hk hM hα_mono hM_div hN_eq (by dsimp; omega)
      fun p hp ↦ ((hind p hp).2 t ht).symm

/-- Backward direction (`thm.reduce`, item 2): multi-term solution yields $N$-system solution. -/
theorem thm_reduce_backward {k N M : ℕ} (hk : 1 ≤ k) (hM : 0 < M) {α : Fin k → ℝ}
    (hα0_pos : 0 < α ⟨0, hk⟩) (_hα0_le : α ⟨0, hk⟩ ≤ 1) (hα_mono : StrictMono α)
    (_hα_step : ∀ (j : ℕ) (hj : j + 1 < k), α ⟨j + 1, hj⟩ - α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1)
    (hM_div : ∀ j : Fin k, ∃ p : ℕ, α j = (p : ℝ) / (M : ℝ))
    (hN_eq : (N : ℝ) = (M : ℝ) * α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
    {a b : ℝ} (hab : a < b) {f : ℝ → (Fin k → ℝ) → ℝ} {x₀ : ℕ → ℝ} {x : ℝ → ℝ}
    (hx : IsMultiTermCaputoSol hk α a b f x₀ x) :
    IsMultiOrderCaputoSol (fun _ : Fin N ↦ 1 / (M : ℝ)) a b
      (singleTermRHS M α f) (singleTermInit N M x₀)
      (fun t j ↦ caputoDerivWithin ((j.1 : ℝ) * (1 / (M : ℝ))) a b x t) := by
  have hN_pos := singleTermDim_pos hk hM hα0_pos hα_mono hN_eq; let γ : ℝ := 1 / (M : ℝ)
  have hγ_pos : 0 < γ := div_pos one_pos (Nat.cast_pos.mpr hM)
  have hα_top : α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = (N : ℝ) * γ := by
    dsimp only [γ]; rw [hN_eq]; field_simp [Nat.cast_ne_zero.mpr hM.ne']
  obtain ⟨hcap_lt, hcap_step⟩ :=
    thm_Cap3_part1 (hα_top ▸ mul_pos (Nat.cast_pos.mpr hN_pos) hγ_pos) hab hx.isContCaputoDiffOn
  have hstep (j : Fin N) (hj_pos : 0 < j.1) := hcap_step ((j.1 : ℝ) * γ) γ
    (mul_pos (Nat.cast_pos.mpr hj_pos) hγ_pos) hγ_pos
    (div_le_one_of_le₀ (by exact_mod_cast hM) (by positivity))
    (hα_top ▸ (show (j.1 : ℝ) * γ + γ = ((j.1 + 1 : ℕ) : ℝ) * γ by push_cast; ring) ▸
      mul_le_mul_of_nonneg_right (by exact_mod_cast j.2) hγ_pos.le)
    (ceil_succ_div_eq_floor_div_add_one hM)
  refine isMultiOrderCaputoSol_iff.mpr ⟨fun j ↦ ?_, ?_, fun t ht j ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · simp only [hj0, Nat.cast_zero, zero_mul, caputoDerivWithin_zero_order]
      rcases Nat.eq_or_lt_of_le hN_pos with hN1 | hN2
      · exact (show 1 / (M : ℝ) = α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ by
          rw [hα_top]; dsimp only [γ]; rw [← hN1, Nat.cast_one, one_mul]) ▸ hx.isContCaputoDiffOn
      · exact (hcap_lt γ hγ_pos (hα_top ▸ lt_mul_of_one_lt_left hγ_pos (by exact_mod_cast hN2))).1
    · exact (hstep j hj_pos).1
  · ext j; rw [singleTermInit_apply]; by_cases hdvd : M ∣ j.1
    · obtain ⟨l, hl⟩ := hdvd; have hord : (j.1 : ℝ) * γ = l := by
        dsimp only [γ]; rw [hl]; push_cast; field_simp [Nat.cast_ne_zero.mpr hM.ne']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨l, hl⟩ h,
        show j.1 / M = l by rw [hl, Nat.mul_div_cancel_left l hM], hord]
      exact multiTerm_natCast_left hab hx
        (hord ▸ hα_top ▸ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr j.2) hγ_pos)
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hdvd (h0 ▸ dvd_zero M)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
      refine (hcap_lt ((j.1 : ℝ) * γ) (mul_pos (Nat.cast_pos.mpr hj_pos) hγ_pos)
        (hα_top ▸ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr j.2) hγ_pos)).2.2 fun n hn ↦
        hdvd ⟨n, Nat.cast_injective (R := ℝ) (by
          dsimp only [γ] at hn; push_cast; field_simp [Nat.cast_ne_zero.mpr hM.ne'] at hn
          linarith)⟩
  · have hc : caputoDerivWithin γ a b (fun s ↦ caputoDerivWithin ((j.1 : ℝ) * γ) a b x s) t =
        caputoDerivWithin (((j.1 + 1 : ℕ) : ℝ) * γ) a b x t := by
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos; · simp [hj0]
      · simpa [show (j.1 : ℝ) * γ + γ = ((j.1 + 1 : ℕ) : ℝ) * γ by push_cast; ring] using
          (hstep j hj_pos).2 t ht
    rw [hc]; by_cases hj1 : j.1 + 1 < N
    · rw [singleTermRHS_apply, dite_eq_left_of_eq_true (eq_true hj1)]
    · rw [singleTermRHS_eval_last hk hM hα_mono hM_div hN_eq hj1 (fun _ _ ↦ rfl),
        show ((j.1 + 1 : ℕ) : ℝ) * γ = α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ by
          rw [show j.1 + 1 = N by omega, hα_top], hx.caputoDerivWithin_eq ht]

/-- Literal `eqn.reduction3` RHS (`main.tex:679-680`), with spurious ${}^C D_a^{\alpha_j}$. -/
noncomputable def singleTermRHSLiteral {k N : ℕ} (M : ℕ) (α : Fin k → ℝ) (a b : ℝ)
    (f : ℝ → (Fin k → ℝ) → ℝ) (t : ℝ) (X : ℝ → Fin N → ℝ) (j : Fin N) : ℝ :=
  if hj : j.1 + 1 < N then X t ⟨j.1 + 1, hj⟩ else f t (fun i ↦
    if i.1 = 0 then if h0 : 0 < N then X t ⟨0, h0⟩ else 0
    else if hidx : Nat.floor ((M : ℝ) * α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩) < N
      then caputoDerivWithin (α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩) a b (fun s ↦ X s
        ⟨Nat.floor ((M : ℝ) * α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩), hidx⟩) t else 0)

/-- Definitional unfolding of `singleTermRHSLiteral`. -/
lemma singleTermRHSLiteral_def {k N : ℕ} (M : ℕ) (α : Fin k → ℝ) (a b : ℝ)
    (f : ℝ → (Fin k → ℝ) → ℝ) : singleTermRHSLiteral (N := N) M α a b f = fun t X j ↦
      if hj : j.1 + 1 < N then X t ⟨j.1 + 1, hj⟩ else f t (fun i ↦ if i.1 = 0 then if h0 : 0 < N
        then X t ⟨0, h0⟩ else 0 else if hidx : Nat.floor ((M : ℝ) * α ⟨i.1 - 1,
          (Nat.sub_le _ _).trans_lt i.2⟩) < N then caputoDerivWithin (α ⟨i.1 - 1,
          (Nat.sub_le _ _).trans_lt i.2⟩) a b (fun s ↦ X s ⟨Nat.floor ((M : ℝ) * α ⟨i.1 - 1,
            (Nat.sub_le _ _).trans_lt i.2⟩), hidx⟩) t else 0) := by rfl

/-- Pointwise evaluation lemma for `singleTermRHSLiteral`. -/
@[simp, grind =] theorem singleTermRHSLiteral_apply {k N : ℕ} (M : ℕ) (α : Fin k → ℝ)
    (a b : ℝ) (f : ℝ → (Fin k → ℝ) → ℝ) (t : ℝ) (X : ℝ → Fin N → ℝ) (j : Fin N) :
    singleTermRHSLiteral M α a b f t X j = if hj : j.1 + 1 < N then X t ⟨j.1 + 1, hj⟩ else f t
      (fun i ↦ if i.1 = 0 then if h0 : 0 < N then X t ⟨0, h0⟩ else 0 else if hidx : Nat.floor
        ((M : ℝ) * α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩) < N then caputoDerivWithin
        (α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩) a b (fun s ↦ X s ⟨Nat.floor ((M : ℝ) *
          α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩), hidx⟩) t else 0) := by rfl

/-- Counterexample for literal Eq. (11) (`eqn.reduction3`): literal Eq. (11) fails item 1 of
Theorem 13 (`thm.reduce`) universally. -/
theorem thm_reduce_counterexample :
    ¬ ∀ (k N M : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N) (_ : 0 < M) (α : Fin k → ℝ) (_ : 0 < α ⟨0, hk⟩)
      (_ : α ⟨0, hk⟩ ≤ 1) (_ : StrictMono α) (_ : ∀ (j : ℕ) (hj : j + 1 < k), α ⟨j + 1, hj⟩ -
        α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1) (_ : ∀ j : Fin k, ∃ p : ℕ, α j = (p : ℝ) / (M : ℝ))
      (_ : ∀ M' : ℕ, 0 < M' → (∀ j : Fin k, ∃ p : ℕ, α j = (p : ℝ) / (M' : ℝ)) → M ≤ M')
      (_ : (N : ℝ) = (M : ℝ) * α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) (a b : ℝ) (_ : a < b)
      (f : ℝ → (Fin k → ℝ) → ℝ) (_ : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
      (_ : ∃ L : ℝ, ∀ t ∈ Icc a b, ∀ y z : Fin k → ℝ, |f t y - f t z| ≤ L * ‖y - z‖)
      (x₀ : ℕ → ℝ) (X : ℝ → Fin N → ℝ),
      (∀ i : Fin N, IsContCaputoDiffOn (1 / (M : ℝ)) a b (fun t ↦ X t i)) →
      (∀ (i : Fin k), i.1 + 1 < k → ∀ (hidx : Nat.floor ((M : ℝ) * α i) < N),
        IsContCaputoDiffOn (α i) a b (fun s ↦ X s ⟨Nat.floor ((M : ℝ) * α i), hidx⟩)) →
      X a = singleTermInit N M x₀ → (∀ t ∈ Icc a b, ∀ j : Fin N, caputoDerivWithin
        (1 / (M : ℝ)) a b (fun s ↦ X s j) t = singleTermRHSLiteral M α a b f t X j) →
      IsMultiTermCaputoSol hk α a b f x₀ (fun t ↦ X t ⟨0, hN⟩) := by
  intro hall; let α : Fin 2 → ℝ := ![1, 2]; let f : ℝ → (Fin 2 → ℝ) → ℝ := fun _ y ↦ y 1
  let x₀ : ℕ → ℝ := fun _ ↦ 0; let X : ℝ → Fin 2 → ℝ := fun t ↦ ![t ^ 2 / 2, t]
  have hX0 : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 2 / 2) := by fun_prop
  have hd0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      caputoDerivWithin ((1 : ℕ) : ℝ) 0 1 (fun s ↦ s ^ 2 / 2) t = t := by
    rw [caputo_natCast_smooth hX0 ht, iteratedDeriv_one]; simp
  have hpt := (hall 2 2 1 (by decide) (by decide) (by decide) α (by norm_num [α])
    (by norm_num [α]) (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢)
    (fun j hj ↦ by rcases (by omega : j = 0) with rfl; norm_num [α])
    (fun j ↦ by fin_cases j <;> [exact ⟨1, by norm_num [α]⟩; exact ⟨2, by norm_num [α]⟩])
    (fun _ hM' _ ↦ hM')
    (by norm_num [α]) 0 1 zero_lt_one f ((continuous_apply 1).comp continuous_snd).continuousOn
    ⟨1, fun _ _ y z ↦ by simpa [← Real.norm_eq_abs] using norm_le_pi_norm (y - z) 1⟩ x₀ X
    (fun i ↦ by
      rw [Nat.cast_one, div_one, ← Nat.cast_one (R := ℝ), isContCaputoDiffOn_natCast_iff]
      fin_cases i <;> exact (by dsimp [X]; fun_prop : ContDiff ℝ ∞ _).contDiffOn.of_le (by simp))
    (fun i hi hidx ↦ by
      fin_cases i
      · have hα0 : α 0 = ((1 : ℕ) : ℝ) := by norm_num [α]
        have hidx1 : (⟨Nat.floor (((1 : ℕ) : ℝ) * α 0), hidx⟩ : Fin 2) = 1 := by
          ext; dsimp only; norm_num [hα0]
        have hfun : (fun s ↦ X s ⟨Nat.floor (((1 : ℕ) : ℝ) * α 0), hidx⟩) = id := by
          ext s; change X s ⟨Nat.floor (((1 : ℕ) : ℝ) * α 0), hidx⟩ = s; rw [hidx1]; rfl
        change IsContCaputoDiffOn (α 0) 0 1 (fun s ↦ X s ⟨Nat.floor (((1 : ℕ) : ℝ) * α 0), hidx⟩)
        rw [hfun, hα0, isContCaputoDiffOn_natCast_iff]
        exact (contDiff_id : ContDiff ℝ 1 id).contDiffOn
      · exact absurd hi (by decide))
    (by ext i; fin_cases i <;> simp [X, x₀, singleTermInit_apply]) fun t ht j ↦ by
      rw [Nat.cast_one, div_one, singleTermRHSLiteral_apply]; fin_cases j <;>
        [simpa [X] using hd0 ht; simp [f, X, show α 0 = ((1 : ℕ) : ℝ) by norm_num [α]]]
    ).caputoDerivWithin_eq (t := 0) ⟨le_rfl, zero_le_one⟩
  have hlhs : caputoDerivWithin ((2 : ℕ) : ℝ) 0 1 (fun t ↦ X t 0) 0 = 1 := by
    rw [show (fun t ↦ X t 0) = (fun t : ℝ ↦ t ^ 2 / 2) from rfl,
      caputo_natCast_smooth hX0 ⟨le_rfl, zero_le_one⟩, iteratedDeriv_succ, iteratedDeriv_one]
    simp [show deriv (fun s : ℝ ↦ s ^ 2 / 2) = id from funext fun s ↦ by simp]
  simp only [Fin.mk_zero, show α ⟨2 - 1, Nat.sub_lt (by decide) zero_lt_one⟩ = ((2 : ℕ) : ℝ) by
    norm_num [α], hlhs, f] at hpt
  rw [ite_eq_right_iff.mpr (by decide), show α ⟨(1 : Fin 2).1 - 1,
    (Nat.sub_le _ _).trans_lt (1 : Fin 2).2⟩ = ((1 : ℕ) : ℝ) by norm_num [α]] at hpt
  exact one_ne_zero (hpt.trans (by simpa [X] using hd0 ⟨le_rfl, zero_le_one⟩))

/-! ### 4. Existence, Uniqueness, and Agreement (`cor.1`) -/

/-- Corollary (`cor.1`): unique solutions for multi-term IVP and reduced $N$-system match. -/
theorem cor_1 {k N M : ℕ} (hk : 1 ≤ k) (hM : 0 < M) {α : Fin k → ℝ}
    (hα0_pos : 0 < α ⟨0, hk⟩) (hα0_le : α ⟨0, hk⟩ ≤ 1) (hα_mono : StrictMono α)
    (hα_step : ∀ (j : ℕ) (hj : j + 1 < k), α ⟨j + 1, hj⟩ - α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1)
    (hM_div : ∀ j : Fin k, ∃ p : ℕ, α j = (p : ℝ) / (M : ℝ))
    (hN_eq : (N : ℝ) = (M : ℝ) * α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
    {a b : ℝ} (hab : a < b) {f : ℝ → (Fin k → ℝ) → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_lip : ∃ L : ℝ, ∀ t ∈ Icc a b, ∀ y z : Fin k → ℝ, |f t y - f t z| ≤ L * ‖y - z‖)
    (x₀ : ℕ → ℝ) :
    ((∃ X : ℝ → Fin N → ℝ, IsMultiOrderCaputoSol (fun _ : Fin N ↦ 1 / (M : ℝ)) a b
        (singleTermRHS M α f) (singleTermInit N M x₀) X) ∧ ∀ X₁ X₂ : ℝ → Fin N → ℝ,
      IsMultiOrderCaputoSol (fun _ : Fin N ↦ 1 / (M : ℝ)) a b (singleTermRHS M α f)
        (singleTermInit N M x₀) X₁ → IsMultiOrderCaputoSol (fun _ : Fin N ↦ 1 / (M : ℝ)) a b
        (singleTermRHS M α f) (singleTermInit N M x₀) X₂ → EqOn X₁ X₂ (Icc a b)) ∧
    ((∃ x : ℝ → ℝ, IsMultiTermCaputoSol hk α a b f x₀ x) ∧ ∀ x₁ x₂ : ℝ → ℝ,
      IsMultiTermCaputoSol hk α a b f x₀ x₁ → IsMultiTermCaputoSol hk α a b f x₀ x₂ →
      EqOn x₁ x₂ (Icc a b)) ∧
    (∀ (x : ℝ → ℝ) (X : ℝ → Fin N → ℝ), IsMultiTermCaputoSol hk α a b f x₀ x →
      IsMultiOrderCaputoSol (fun _ : Fin N ↦ 1 / (M : ℝ)) a b
        (singleTermRHS M α f) (singleTermInit N M x₀) X →
      EqOn x (fun t ↦ X t ⟨0, Nat.cast_pos.mp (hN_eq ▸ mul_pos (Nat.cast_pos.mpr hM)
        (hα0_pos.trans_le (hα_mono.monotone (Fin.le_def.mpr (Nat.zero_le _)))))⟩) (Icc a b) ∧
        ∀ t ∈ Icc a b, ∀ j : Fin N,
          X t j = caputoDerivWithin ((j.1 : ℝ) * (1 / (M : ℝ))) a b x t) := by
  have hN_pos := singleTermDim_pos hk hM hα0_pos hα_mono hN_eq
  let fl (i : Fin k) := Nat.floor ((M : ℝ) * α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩)
  obtain ⟨hc, hl⟩ := shiftSysRHS_cont_lip hf_cont hf_lip
    (fun i ↦ if i.1 = 0 then true else decide (fl i < N))
    (fun i ↦ if i.1 = 0 then ⟨0, hN_pos⟩ else if h : fl i < N then ⟨_, h⟩ else ⟨0, hN_pos⟩)
    (singleTermRHS M α f) fun t w j ↦ by
      rw [singleTermRHS_apply]; split_ifs with hj; · rfl
      · congr 1; ext i; by_cases hi0 : i.1 = 0 <;> [simp [hi0]; by_cases hidx : fl i < N <;>
          simp [fl, hi0, hidx]]
  obtain ⟨⟨X₀, hX₀⟩, hX_uniq⟩ := existsUnique_singleOrderCaputoSol
    (x₀ := singleTermInit N M x₀) hab (div_pos one_pos (Nat.cast_pos.mpr hM))
    (div_le_one_of_le₀ (by exact_mod_cast hM) (by positivity)) hc hl
  have hbwd {x : ℝ → ℝ} (hx : IsMultiTermCaputoSol hk α a b f x₀ x) :=
    thm_reduce_backward hk hM hα0_pos hα0_le hα_mono hα_step hM_div hN_eq hab hx
  refine ⟨⟨⟨X₀, hX₀⟩, hX_uniq⟩, ⟨⟨fun t ↦ X₀ t ⟨0, hN_pos⟩, thm_reduce_forward hk hM hα0_pos
    hα0_le hα_mono hα_step hM_div hN_eq hab hX₀⟩, fun x₁ x₂ hx₁ hx₂ t ht ↦ by
      simpa using congrFun (hX_uniq _ _ (hbwd hx₁) (hbwd hx₂) ht) ⟨0, hN_pos⟩⟩,
    fun x X hx hX ↦ ⟨fun t ht ↦ by simpa using congrFun (hX_uniq _ _ (hbwd hx) hX ht) ⟨0, hN_pos⟩,
      fun t ht j ↦ (congrFun (hX_uniq _ _ (hbwd hx) hX ht) j).symm⟩⟩

/-- Rational-order specialization of `cor_1` deriving `M` and `N` from `∀ j, ∃ q : ℚ, α j = q`. -/
theorem cor_1_of_rat {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα0_pos : 0 < α ⟨0, hk⟩) (hα0_le : α ⟨0, hk⟩ ≤ 1) (hα_mono : StrictMono α)
    (hα_step : ∀ (j : ℕ) (hj : j + 1 < k), α ⟨j + 1, hj⟩ - α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1)
    (hα_rat : ∀ j : Fin k, ∃ q : ℚ, α j = (q : ℝ))
    {a b : ℝ} (hab : a < b) {f : ℝ → (Fin k → ℝ) → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_lip : ∃ L : ℝ, ∀ t ∈ Icc a b, ∀ y z : Fin k → ℝ, |f t y - f t z| ≤ L * ‖y - z‖)
    (x₀ : ℕ → ℝ) :
    (∃ x : ℝ → ℝ, IsMultiTermCaputoSol hk α a b f x₀ x) ∧
      (∀ x₁ x₂ : ℝ → ℝ, IsMultiTermCaputoSol hk α a b f x₀ x₁ →
        IsMultiTermCaputoSol hk α a b f x₀ x₂ → EqOn x₁ x₂ (Icc a b)) := by
  obtain ⟨M, N, hM_pos, hM_div, hN_eq⟩ := exists_common_denom_of_rat hk hα0_pos hα_mono hα_rat
  exact (cor_1 hk hM_pos hα0_pos hα0_le hα_mono hα_step
    (fun j ↦ let ⟨p, _, hp⟩ := hM_div j; ⟨p, hp⟩) hN_eq hab hf_cont hf_lip x₀).2.1

/-! ### 5. Multi-Order Reduction (`thm.reduce1`) and Counterexample -/

/-- Step orders $\beta_0 = \alpha_0$, $\beta_j = \alpha_j - \alpha_{j-1}$ (`thm.reduce1`). -/
def multiOrderSteps {k : ℕ} (α : Fin k → ℝ) (j : Fin k) : ℝ :=
  if j.1 = 0 then α j else α j - α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩

/-- Definitional unfolding of `multiOrderSteps`. -/
lemma multiOrderSteps_def {k : ℕ} (α : Fin k → ℝ) : multiOrderSteps α = fun j ↦
    if j.1 = 0 then α j else α j - α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩ := by rfl

/-- Component evaluation lemma for `multiOrderSteps`. -/
@[simp, grind =] theorem multiOrderSteps_apply {k : ℕ} (α : Fin k → ℝ) (j : Fin k) :
    multiOrderSteps α j =
      if j.1 = 0 then α j else α j - α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩ := by rfl

/-- RHS of the reduced $k$-dimensional multi-order Caputo system (`eqn.reduction5`). -/
def multiOrderRHS {k : ℕ} (f : ℝ → (Fin k → ℝ) → ℝ) (t : ℝ) (y : Fin k → ℝ) (j : Fin k) : ℝ :=
  if hj : j.1 + 1 < k then y ⟨j.1 + 1, hj⟩ else f t y

/-- Definitional unfolding of `multiOrderRHS`. -/
lemma multiOrderRHS_def {k : ℕ} (f : ℝ → (Fin k → ℝ) → ℝ) : multiOrderRHS f =
    fun t y j ↦ if hj : j.1 + 1 < k then y ⟨j.1 + 1, hj⟩ else f t y := by rfl

/-- Pointwise evaluation lemma for `multiOrderRHS`. -/
@[simp, grind =] theorem multiOrderRHS_apply {k : ℕ} (f : ℝ → (Fin k → ℝ) → ℝ)
    (t : ℝ) (y : Fin k → ℝ) (j : Fin k) :
    multiOrderRHS f t y j = if hj : j.1 + 1 < k then y ⟨j.1 + 1, hj⟩ else f t y := by rfl

/-- Repaired initial vector (`eqn.reduction6`): $x_0(l)$ when $\alpha_{j-1} = l$, else $0$. -/
noncomputable def multiOrderInit {k : ℕ} (α : Fin k → ℝ) (x₀ : ℕ → ℝ) (j : Fin k) : ℝ :=
  if j.1 = 0 then x₀ 0 else @ite ℝ (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩ =
    (Nat.floor (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) : ℝ)) (Classical.propDecidable _)
    (x₀ (Nat.floor (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩))) 0

/-- Definitional unfolding of `multiOrderInit`. -/
lemma multiOrderInit_def {k : ℕ} (α : Fin k → ℝ) (x₀ : ℕ → ℝ) : multiOrderInit α x₀ = fun j ↦
    if j.1 = 0 then x₀ 0 else @ite ℝ (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩ = (Nat.floor
      (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) : ℝ)) (Classical.propDecidable _) (x₀
        (Nat.floor (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩))) 0 := by rfl

/-- Component evaluation lemma for `multiOrderInit`. -/
@[simp, grind =] theorem multiOrderInit_apply {k : ℕ} (α : Fin k → ℝ) (x₀ : ℕ → ℝ) (j : Fin k) :
    multiOrderInit α x₀ j = if j.1 = 0 then x₀ 0 else @ite ℝ (α ⟨j.1 - 1,
      (Nat.sub_le _ _).trans_lt j.2⟩ = (Nat.floor (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) :
      ℝ)) (Classical.propDecidable _)
      (x₀ (Nat.floor (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩))) 0 := by rfl

private lemma multiOrderInit_natCast {k : ℕ} (α : Fin k → ℝ) (x₀ : ℕ → ℝ) {j : Fin k}
    (hj : j.1 ≠ 0) {l : ℕ} (hl : α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩ = (l : ℝ)) :
    multiOrderInit α x₀ j = x₀ l := by
  rw [multiOrderInit_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj, hl, Nat.floor_natCast,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma multiOrderInit_nonNat {k : ℕ} (α : Fin k → ℝ) (x₀ : ℕ → ℝ) {j : Fin k}
    (hj : j.1 ≠ 0) (hnn : ∀ l : ℕ, α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩ ≠ (l : ℝ)) :
    multiOrderInit α x₀ j = 0 := by
  rw [multiOrderInit_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
    ite_eq_right_iff.mpr fun h ↦ absurd h (hnn _)]

private lemma multiOrderSteps_mem_Ioc {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα0_pos : 0 < α ⟨0, hk⟩) (hα0_le : α ⟨0, hk⟩ ≤ 1) (hα_mono : StrictMono α)
    (hα_step : ∀ (j : ℕ) (hj : j + 1 < k), α ⟨j + 1, hj⟩ - α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1) :
    ∀ j : Fin k, 0 < multiOrderSteps α j ∧ multiOrderSteps α j ≤ 1 := fun j ↦ by
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
  · rw [show j = ⟨0, hk⟩ from Fin.ext hj0, multiOrderSteps_apply]; simp [hα0_pos, hα0_le]
  · rw [multiOrderSteps_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj_pos.ne']
    exact ⟨sub_pos.mpr (hα_mono (by simp only [Fin.lt_def]; omega)),
      congrArg α (Fin.ext (by dsimp; omega) : j = ⟨(j.1 - 1) + 1, by have := j.2; omega⟩) ▸
        hα_step (j.1 - 1) (by have := j.2; omega)⟩

private lemma multiOrder_semigroup_step {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα0_pos : 0 < α ⟨0, hk⟩) (hα_mono : StrictMono α)
    (hα_step : ∀ (j : ℕ) (hj : j + 1 < k), α ⟨j + 1, hj⟩ - α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1)
    (hα_no_int : ∀ (j : ℕ) (hj : j + 1 < k) (m : ℕ),
      ¬ (α ⟨j, Nat.lt_of_succ_lt hj⟩ < (m : ℝ) ∧ (m : ℝ) < α ⟨j + 1, hj⟩))
    {a b : ℝ} (hab : a < b) {x : ℝ → ℝ}
    (hx_top : IsContCaputoDiffOn (α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) a b x) {j : Fin k}
    (hj_pos : 0 < j.1) : IsContCaputoDiffOn (multiOrderSteps α j) a b
      (caputoDerivWithin (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a b x) ∧
      ∀ t ∈ Icc a b, caputoDerivWithin (multiOrderSteps α j) a b
        (caputoDerivWithin (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a b x) t =
        caputoDerivWithin (α j) a b x t := by
  let prev := α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩
  have hpp := ord_pos hk hα0_pos hα_mono ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩
  have hlt : prev < α j := hα_mono (by simp only [Fin.lt_def]; omega)
  have h1 : α j = α ⟨(j.1 - 1) + 1, by have := j.2; omega⟩ :=
    congrArg α (Fin.ext (by dsimp; omega))
  have hs := (thm_Cap3_part1 (ord_pos hk hα0_pos hα_mono _) hab hx_top).2 prev (α j - prev)
    hpp (sub_pos.mpr hlt) (h1 ▸ hα_step (j.1 - 1) (by have := j.2; omega))
    ((add_sub_cancel prev (α j)).symm ▸ hα_mono.monotone (by simp only [Fin.le_def]; omega))
    ((add_sub_cancel prev (α j)).symm ▸ ceil_add_eq_floor_add_one hpp hlt
      (h1 ▸ hα_no_int (j.1 - 1) (by have := j.2; omega)))
  simpa [multiOrderSteps_apply, hj_pos.ne'] using hs

/-- Forward direction (`thm.reduce1`, item 1): scalar solution yields multi-order solution. -/
theorem thm_reduce1_forward {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα0_pos : 0 < α ⟨0, hk⟩) (_hα0_le : α ⟨0, hk⟩ ≤ 1) (hα_mono : StrictMono α)
    (hα_step : ∀ (j : ℕ) (hj : j + 1 < k), α ⟨j + 1, hj⟩ - α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1)
    (hα_no_int : ∀ (j : ℕ) (hj : j + 1 < k) (m : ℕ),
      ¬ (α ⟨j, Nat.lt_of_succ_lt hj⟩ < (m : ℝ) ∧ (m : ℝ) < α ⟨j + 1, hj⟩))
    {a b : ℝ} (hab : a < b) {f : ℝ → (Fin k → ℝ) → ℝ} {x₀ : ℕ → ℝ} {x : ℝ → ℝ}
    (hx : IsMultiTermCaputoSol hk α a b f x₀ x) :
    IsMultiOrderCaputoSol (multiOrderSteps α) a b (multiOrderRHS f) (multiOrderInit α x₀)
      (fun t j ↦ if j.1 = 0 then x t else caputoDerivWithin
        (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a b x t) := by
  have htp := ord_pos hk hα0_pos hα_mono ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have hcap := (thm_Cap3_part1 htp hab hx.isContCaputoDiffOn).1
  have hsg {j : Fin k} (hj : 0 < j.1) := multiOrder_semigroup_step hk hα0_pos hα_mono
    hα_step hα_no_int hab hx.isContCaputoDiffOn hj
  refine isMultiOrderCaputoSol_iff.mpr ⟨fun j ↦ ?_, ?_, fun t ht j ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · rw [show j = ⟨0, hk⟩ from Fin.ext hj0, multiOrderSteps_apply, ite_eq_left_iff.mpr (by simp)]
      refine ((Nat.eq_or_lt_of_le hk).elim (fun _ ↦ (Fin.ext (by omega) : (⟨0, hk⟩ : Fin k) =
          ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) ▸ hx.isContCaputoDiffOn) fun _ ↦ (hcap _ hα0_pos
        (hα_mono (by simp only [Fin.lt_def]; omega))).1).congr hab fun _ _ ↦ by simp
    · exact (hsg hj_pos).1.congr hab fun _ _ ↦ by simp [hj_pos.ne']
  · ext j; rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · rw [show j = ⟨0, hk⟩ from Fin.ext hj0, ite_eq_left_iff.mpr (by simp), multiOrderInit_apply,
        ite_eq_left_iff.mpr (by simp), ← iteratedDerivWithin_zero (f := x) (s := Icc a b)]
      exact hx.iteratedDerivWithin_eq (Nat.ceil_pos.mpr htp)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_pos.ne']
      have hpl : α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩ <
          α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := hα_mono (by simp only [Fin.lt_def]; omega)
      by_cases hnat : ∃ l : ℕ, α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩ = l
      · obtain ⟨l, hl⟩ := hnat; rw [multiOrderInit_natCast α x₀ hj_pos.ne' hl, hl]
        exact multiTerm_natCast_left hab hx (hl ▸ hpl)
      · push Not at hnat; rw [multiOrderInit_nonNat α x₀ hj_pos.ne' hnat]
        exact (hcap _ (ord_pos hk hα0_pos hα_mono _) hpl).2.2 hnat
  · have hc : caputoDerivWithin (multiOrderSteps α j) a b (fun s ↦ if j.1 = 0 then x s else
        caputoDerivWithin (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a b x s) t =
        caputoDerivWithin (α j) a b x t := by
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
      · simp [hj0, multiOrderSteps_apply]
      · exact (caputoDerivWithin_congr hab ht fun _ _ ↦ by simp [hj_pos.ne']).trans
          ((hsg hj_pos).2 t ht)
    rw [multiOrderRHS_apply, hc]; by_cases hj1 : j.1 + 1 < k; · simp [hj1]
    · rw [dite_eq_right_of_eq_false (eq_false hj1), show j = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
        from Fin.ext (by dsimp; have := j.2; omega), hx.caputoDerivWithin_eq ht]

private lemma exists_nat_order_eq {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ} (hα0_le : α ⟨0, hk⟩ ≤ 1)
    (hα_no_int : ∀ (j : ℕ) (hj : j + 1 < k) (m : ℕ),
      ¬ (α ⟨j, Nat.lt_of_succ_lt hj⟩ < (m : ℝ) ∧ (m : ℝ) < α ⟨j + 1, hj⟩))
    {l : ℕ} (hl_pos : 0 < l) (hl_top : (l : ℝ) < α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) :
    ∃ j₀ : Fin k, j₀.1 + 1 < k ∧ α j₀ = (l : ℝ) := by
  let A := Finset.univ.filter fun i : Fin k ↦ (l : ℝ) ≤ α i
  let j₀ := A.min' ⟨⟨k - 1, _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl_top.le⟩⟩
  have hj₀_le : (l : ℝ) ≤ α j₀ := (Finset.mem_filter.mp (A.min'_mem _)).2
  have hα_eq : α j₀ = l := by
    rcases Nat.eq_zero_or_pos j₀.1 with h0 | hpos
    · rw [show j₀ = ⟨0, hk⟩ from Fin.ext h0] at hj₀_le ⊢
      linarith [show (1 : ℝ) ≤ l by exact_mod_cast hl_pos]
    · have hlt : α ⟨j₀.1 - 1, (Nat.sub_le _ _).trans_lt j₀.2⟩ < l := not_le.mp fun h ↦ by
        have hm := Finset.min'_le A _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [Fin.le_def] at hm; omega
      have hn := hα_no_int (j₀.1 - 1) (by have := j₀.2; omega) l
      rw [show (⟨(j₀.1 - 1) + 1, _⟩ : Fin k) = j₀ from Fin.ext (by dsimp; omega)] at hn
      exact ((eq_or_lt_of_le hj₀_le).resolve_right fun hgt ↦ hn ⟨hlt, hgt⟩).symm
  exact ⟨j₀, Classical.byContradiction fun hge ↦ by
    rw [show j₀ = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ from
      Fin.ext (by have := j₀.2; dsimp; omega)] at hα_eq; linarith, hα_eq⟩

/-- Backward direction (`thm.reduce1`, item 2): multi-order solution yields scalar solution. -/
theorem thm_reduce1_backward {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα0_pos : 0 < α ⟨0, hk⟩) (hα0_le : α ⟨0, hk⟩ ≤ 1) (hα_mono : StrictMono α)
    (hα_step : ∀ (j : ℕ) (hj : j + 1 < k), α ⟨j + 1, hj⟩ - α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1)
    (hα_no_int : ∀ (j : ℕ) (hj : j + 1 < k) (m : ℕ),
      ¬ (α ⟨j, Nat.lt_of_succ_lt hj⟩ < (m : ℝ) ∧ (m : ℝ) < α ⟨j + 1, hj⟩))
    {a b : ℝ} (hab : a < b) {f : ℝ → (Fin k → ℝ) → ℝ} {x₀ : ℕ → ℝ} {X : ℝ → Fin k → ℝ}
    (hX : IsMultiOrderCaputoSol (multiOrderSteps α) a b (multiOrderRHS f)
      (multiOrderInit α x₀) X) :
    IsMultiTermCaputoSol hk α a b f x₀ (fun t ↦ X t ⟨0, hk⟩) := by
  let x : ℝ → ℝ := fun t ↦ X t ⟨0, hk⟩
  have hind : ∀ j (hj : j < k), IsContCaputoDiffOn (α ⟨j, hj⟩) a b x ∧ ∀ t ∈ Icc a b,
      caputoDerivWithin (α ⟨j, hj⟩) a b x t = multiOrderRHS f t (X t) ⟨j, hj⟩ := fun j ↦ by
    induction j with
    | zero => exact fun hj ↦ let h0 : multiOrderSteps α ⟨0, hj⟩ = α ⟨0, hj⟩ := by simp
      ⟨h0 ▸ hX.isContCaputoDiffOn ⟨0, hj⟩, fun t ht ↦ h0 ▸ hX.caputoDerivWithin_eq ht ⟨0, hj⟩⟩
    | succ j ih =>
      intro hj1; have hj : j < k := Nat.lt_of_succ_lt hj1; obtain ⟨ic, ie⟩ := ih hj
      have hs : ∀ t ∈ Icc a b, caputoDerivWithin (α ⟨j, hj⟩) a b x t = X t ⟨j + 1, hj1⟩ :=
        fun t ht ↦ by rw [ie t ht, multiOrderRHS_apply, dite_eq_left hj1]
      have hβ := ord_pos hk hα0_pos hα_mono ⟨j, hj⟩
      have hγ : multiOrderSteps α ⟨j + 1, hj1⟩ = α ⟨j + 1, hj1⟩ - α ⟨j, hj⟩ := by simp
      obtain ⟨hc, he⟩ := thm_Cap3_part2 hβ (sub_pos.mpr (hα_mono (by simp [Fin.lt_def])))
        (hα_step j hj1) ((add_sub_cancel (α ⟨j, hj⟩) (α ⟨j + 1, hj1⟩)).symm ▸
          ceil_add_eq_floor_add_one hβ (hα_mono (by simp [Fin.lt_def])) (hα_no_int j hj1)) hab ic
        ((hγ ▸ hX.isContCaputoDiffOn ⟨j + 1, hj1⟩).congr hab fun t ht ↦ (hs t ht).symm)
        (fun hnn ↦ (hs a ⟨le_rfl, hab.le⟩).trans ((congrFun hX.at_left ⟨j + 1, hj1⟩).trans
          (multiOrderInit_nonNat α x₀ (Nat.succ_ne_zero j) hnn)))
      rw [add_sub_cancel] at hc he; exact ⟨hc, fun t ht ↦ (he t ht).symm.trans
        ((caputoDerivWithin_congr hab ht hs).trans (hγ ▸ hX.caputoDerivWithin_eq ht _))⟩
  obtain ⟨htop_cap, htop_eq⟩ := hind (k - 1) (Nat.sub_lt hk zero_lt_one)
  refine isMultiTermCaputoSol_iff.mpr ⟨htop_cap, fun l hl ↦ ?_, fun t ht ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · simpa [iteratedDerivWithin_zero, multiOrderInit_apply] using congrFun hX.at_left ⟨0, hk⟩
    · obtain ⟨j₀, hj₀1, hα_eq⟩ :=
        exists_nat_order_eq hk hα0_le hα_no_int hl_pos (Nat.lt_ceil.mp hl)
      rw [← caputoDerivWithin_natCast hab ⟨le_rfl, hab.le⟩ x (htop_cap.contDiffOn.of_le
        (Nat.cast_le.mpr (by omega))), ← hα_eq, (hind j₀.1 j₀.2).2 a ⟨le_rfl, hab.le⟩,
        multiOrderRHS_apply, dite_eq_left hj₀1, congrFun hX.at_left ⟨j₀.1 + 1, hj₀1⟩,
        multiOrderInit_natCast α x₀ (Nat.succ_ne_zero j₀.1) (by simpa using hα_eq)]
  · rw [htop_eq t ht, multiOrderRHS_apply, dite_eq_right (by dsimp; omega)]
    congr 1; ext i; rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi0 h, show i = ⟨0, hk⟩ from Fin.ext hi0]
    · have him1 : (i.1 - 1) + 1 < k := by have := i.2; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_pos.ne', (hind (i.1 - 1) _).2 t ht,
        multiOrderRHS_apply, dite_eq_left him1,
        show (⟨(i.1 - 1) + 1, him1⟩ : Fin k) = i from Fin.ext (by dsimp; omega)]

/-- Literal $1$-based reading of `eqn.reduction6` (`main.tex:741`). -/
def multiOrderInitLiteralOne {k : ℕ} (x₀ : ℕ → ℝ) (j : Fin k) : ℝ :=
  if j.1 = 0 then x₀ 0 else x₀ (j.1 + 1)

/-- Definitional unfolding of `multiOrderInitLiteralOne`. -/
lemma multiOrderInitLiteralOne_def {k : ℕ} (x₀ : ℕ → ℝ) : multiOrderInitLiteralOne (k := k) x₀ =
    fun j ↦ if j.1 = 0 then x₀ 0 else x₀ (j.1 + 1) := by rfl

/-- Component evaluation lemma for `multiOrderInitLiteralOne`. -/
@[simp, grind =] theorem multiOrderInitLiteralOne_apply {k : ℕ} (x₀ : ℕ → ℝ) (j : Fin k) :
    multiOrderInitLiteralOne x₀ j = if j.1 = 0 then x₀ 0 else x₀ (j.1 + 1) := by rfl

/-- Literal $0$-based reading of `eqn.reduction6` (`main.tex:741`). -/
def multiOrderInitLiteralZero {k : ℕ} (x₀ : ℕ → ℝ) (j : Fin k) : ℝ :=
  if j.1 = 0 then x₀ 0 else x₀ j.1

/-- Definitional unfolding of `multiOrderInitLiteralZero`. -/
lemma multiOrderInitLiteralZero_def {k : ℕ} (x₀ : ℕ → ℝ) :
    multiOrderInitLiteralZero (k := k) x₀ = fun j ↦ if j.1 = 0 then x₀ 0 else x₀ j.1 := by rfl

/-- Component evaluation lemma for `multiOrderInitLiteralZero`. -/
@[simp, grind =] theorem multiOrderInitLiteralZero_apply {k : ℕ} (x₀ : ℕ → ℝ) (j : Fin k) :
    multiOrderInitLiteralZero x₀ j = if j.1 = 0 then x₀ 0 else x₀ j.1 := by rfl

/-- Counterexample for literal Eq. (14) (`eqn.reduction6`): literal Eq. (14) fails for $1$- and
$0$-based indices. -/
theorem thm_reduce1_counterexample :
    (¬ ∀ (k : ℕ) (hk : 1 ≤ k) (α : Fin k → ℝ) (_ : 0 < α ⟨0, hk⟩) (_ : α ⟨0, hk⟩ ≤ 1)
      (_ : StrictMono α) (_ : ∀ (j : ℕ) (hj : j + 1 < k), α ⟨j + 1, hj⟩ -
        α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1) (_ : ∀ (j : ℕ) (hj : j + 1 < k) (m : ℕ),
        ¬ (α ⟨j, Nat.lt_of_succ_lt hj⟩ < (m : ℝ) ∧ (m : ℝ) < α ⟨j + 1, hj⟩)) (a b : ℝ)
      (_ : a < b) (f : ℝ → (Fin k → ℝ) → ℝ) (_ : ContinuousOn (Function.uncurry f)
        (Icc a b ×ˢ univ)) (x₀ : ℕ → ℝ)
      (_ : ∀ m : ℕ, Nat.ceil (α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) ≤ m → x₀ m = 0)
      (x : ℝ → ℝ), IsMultiTermCaputoSol hk α a b f x₀ x →
      IsMultiOrderCaputoSol (multiOrderSteps α) a b (multiOrderRHS f)
        (multiOrderInitLiteralOne x₀) (fun t j ↦ if j.1 = 0 then x t else
          caputoDerivWithin (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a b x t)) ∧
    (¬ ∀ (k : ℕ) (hk : 1 ≤ k) (α : Fin k → ℝ) (_ : 0 < α ⟨0, hk⟩) (_ : α ⟨0, hk⟩ ≤ 1)
      (_ : StrictMono α) (_ : ∀ (j : ℕ) (hj : j + 1 < k), α ⟨j + 1, hj⟩ -
        α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1) (_ : ∀ (j : ℕ) (hj : j + 1 < k) (m : ℕ),
        ¬ (α ⟨j, Nat.lt_of_succ_lt hj⟩ < (m : ℝ) ∧ (m : ℝ) < α ⟨j + 1, hj⟩)) (a b : ℝ)
      (_ : a < b) (f : ℝ → (Fin k → ℝ) → ℝ) (_ : ContinuousOn (Function.uncurry f)
        (Icc a b ×ˢ univ)) (x₀ : ℕ → ℝ)
      (_ : ∀ m : ℕ, Nat.ceil (α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) ≤ m → x₀ m = 0)
      (x : ℝ → ℝ), IsMultiTermCaputoSol hk α a b f x₀ x →
      IsMultiOrderCaputoSol (multiOrderSteps α) a b (multiOrderRHS f)
        (multiOrderInitLiteralZero x₀) (fun t j ↦ if j.1 = 0 then x t else
          caputoDerivWithin (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a b x t)) := by
  let α : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]; let f : ℝ → (Fin 3 → ℝ) → ℝ := fun _ _ ↦ 0
  let x₀ : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0; let x : ℝ → ℝ := id
  have hx_sm : ContDiff ℝ ∞ x := contDiff_id
  have htop : α ⟨3 - 1, Nat.sub_lt (by decide) zero_lt_one⟩ = 3 / 2 := by norm_num [α]
  have hceil : Nat.ceil (α ⟨3 - 1, Nat.sub_lt (by decide) zero_lt_one⟩) = 2 := by
    rw [htop, Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hx₀_oob : ∀ m : ℕ, Nat.ceil (α ⟨3 - 1, Nat.sub_lt (by decide) zero_lt_one⟩) ≤ m →
      x₀ m = 0 := fun m hm ↦ by
    rw [hceil] at hm; simp [x₀]; omega
  obtain ⟨hx_cap, hx_val, _⟩ := isContCaputoDiffOn_of_contDiffOn_ceil (α := α ⟨3 - 1,
    Nat.sub_lt (by decide) zero_lt_one⟩) (by rw [htop]; norm_num) zero_lt_one
    (hx_sm.contDiffOn.of_le (by simp))
  have hd2 : EqOn (iteratedDerivWithin 2 x (Icc 0 1)) 0 (Icc 0 1) := fun s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hx_sm.contDiffAt.of_le (by simp)) hs, iteratedDeriv_succ, iteratedDeriv_one]; simp [x]
  have hx_sol : IsMultiTermCaputoSol (by decide : 1 ≤ 3) α 0 1 f x₀ x :=
    isMultiTermCaputoSol_iff.mpr ⟨hx_cap, fun j hj ↦ by
      rw [hceil] at hj; rcases Nat.eq_zero_or_pos j with rfl | _; · simp [x, x₀]
      · rw [show j = 1 by omega, iteratedDerivWithin_one, derivWithin_id 0 (Icc 0 1)
          ((uniqueDiffOn_Icc zero_lt_one).uniqueDiffWithinAt ⟨le_rfl, zero_le_one⟩)]; simp [x₀],
      fun t ht ↦ by rw [hx_val t ht, hceil, Nat.cast_two, htop, rlIntegral_congr
        (hd2.mono (Icc_subset_Icc_right ht.2)) ht.1, rlIntegral_zero]⟩
  have hm : StrictMono α := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [α]
  have hs : ∀ j hj, α ⟨j + 1, hj⟩ - α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1 := fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> norm_num [α]
  have hn : ∀ j hj (m : ℕ), ¬ (α ⟨j, Nat.lt_of_succ_lt hj⟩ < m ∧ (m : ℝ) < α ⟨j + 1, hj⟩) :=
    fun j hj m ⟨a, b⟩ ↦ by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      rcases m with _ | _ | m <;> norm_num [α] at a <;> norm_num [α] at b <;>
        linarith [show (0 : ℝ) ≤ m by positivity]
  refine ⟨fun hall ↦ ?_, fun hall ↦ ?_⟩
  · have hp := congrFun (hall 3 (by decide) α (by norm_num [α]) (by norm_num [α]) hm hs hn 0 1
      zero_lt_one f continuousOn_const x₀ hx₀_oob x hx_sol).at_left (2 : Fin 3)
    rw [ite_eq_right_iff.mpr (by decide), show α ⟨(2 : Fin 3).1 - 1, _⟩ = ((1 : ℕ) : ℝ) by
      norm_num [α], caputo_natCast_smooth hx_sm ⟨le_rfl, zero_le_one⟩, iteratedDeriv_one] at hp
    simp [x, x₀] at hp
  · have hp := congrFun (hall 3 (by decide) α (by norm_num [α]) (by norm_num [α]) hm hs hn 0 1
      zero_lt_one f continuousOn_const x₀ hx₀_oob x hx_sol).at_left (1 : Fin 3)
    rw [ite_eq_right_iff.mpr (by decide), show α ⟨(1 : Fin 3).1 - 1, _⟩ = 1 / 2 by norm_num [α],
      (isContCaputoDiffOn_of_contDiffOn_ceil (α := 1 / 2) (by norm_num) zero_lt_one
        (hx_sm.contDiffOn.of_le (by simp))).2.2 fun n hn ↦ by
          rcases n with _ | n <;> norm_num at hn; linarith] at hp; simp [x₀] at hp

/-- RHS of the reduced commensurate single-term system when $\alpha_{k-1} \le 1$
(`rem.reduce`(ii)). -/
def commensurateRHS {k N : ℕ} (p : Fin k → ℕ) (f : ℝ → (Fin k → ℝ) → ℝ)
    (t : ℝ) (y : Fin N → ℝ) (j : Fin N) : ℝ :=
  if hj : j.1 + 1 < N then y ⟨j.1 + 1, hj⟩
  else f t (fun i ↦ if i.1 = 0 then if h0 : 0 < N then y ⟨0, h0⟩ else 0
    else if hidx : p ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩ < N
      then y ⟨p ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩, hidx⟩ else 0)

/-- Definitional unfolding of `commensurateRHS`. -/
lemma commensurateRHS_def {k N : ℕ} (p : Fin k → ℕ) (f : ℝ → (Fin k → ℝ) → ℝ) :
    commensurateRHS (N := N) p f = fun t y j ↦
      if hj : j.1 + 1 < N then y ⟨j.1 + 1, hj⟩
      else f t (fun i ↦ if i.1 = 0 then if h0 : 0 < N then y ⟨0, h0⟩ else 0
        else if hidx : p ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩ < N
          then y ⟨p ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩, hidx⟩ else 0) := by
  rfl

/-- Pointwise evaluation lemma for `commensurateRHS`. -/
@[simp, grind =] theorem commensurateRHS_apply {k N : ℕ} (p : Fin k → ℕ)
    (f : ℝ → (Fin k → ℝ) → ℝ) (t : ℝ) (y : Fin N → ℝ) (j : Fin N) :
    commensurateRHS p f t y j =
      if hj : j.1 + 1 < N then y ⟨j.1 + 1, hj⟩
      else f t (fun i ↦ if i.1 = 0 then if h0 : 0 < N then y ⟨0, h0⟩ else 0
        else if hidx : p ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩ < N
          then y ⟨p ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩, hidx⟩ else 0) := by
  rfl

/-- Initial vector for the commensurate single-term reduction when $\alpha_{k-1} \le 1$. -/
def commensurateInit (N : ℕ) (x₀ : ℕ → ℝ) (j : Fin N) : ℝ :=
  if j.1 = 0 then x₀ 0 else 0

/-- Definitional unfolding of `commensurateInit`. -/
lemma commensurateInit_def (N : ℕ) (x₀ : ℕ → ℝ) :
    commensurateInit N x₀ = fun j ↦ if j.1 = 0 then x₀ 0 else 0 := by rfl

/-- Component evaluation lemma for `commensurateInit`. -/
@[simp, grind =] theorem commensurateInit_apply (N : ℕ) (x₀ : ℕ → ℝ) (j : Fin N) :
    commensurateInit N x₀ j = if j.1 = 0 then x₀ 0 else 0 := by rfl

/-- Commensurate-order reduction (`rem.reduce`(ii)): if $\alpha_{k-1} \le 1$ and the orders
$\alpha_j$ are commensurate ($\alpha_j / \alpha_0 \in \mathbb{Q}$), then the multi-term IVP is
equivalent to a single-term system of order $\gamma = \alpha_0 / M \in (0, 1]$ without requiring
the $\alpha_j$ to be rational. -/
theorem rem_reduce_commensurate {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα0_pos : 0 < α ⟨0, hk⟩) (hα_mono : StrictMono α)
    (hα_top : α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ≤ 1)
    (hcomm : ∀ j : Fin k, ∃ q : ℚ, α j / α ⟨0, hk⟩ = (q : ℝ))
    {a b : ℝ} (hab : a < b) (f : ℝ → (Fin k → ℝ) → ℝ) (x₀ : ℕ → ℝ) :
    ∃ (N : ℕ) (hN : 1 ≤ N) (γ : ℝ) (p : Fin k → ℕ),
      0 < γ ∧ γ ≤ 1 ∧ (N : ℝ) * γ = α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ∧
      (∀ j : Fin k, α j = (p j : ℝ) * γ) ∧
      (∀ X : ℝ → Fin N → ℝ,
        IsMultiOrderCaputoSol (fun _ : Fin N ↦ γ) a b (commensurateRHS p f)
          (commensurateInit N x₀) X →
        IsMultiTermCaputoSol hk α a b f x₀ (fun t ↦ X t ⟨0, hN⟩)) ∧
      (∀ x : ℝ → ℝ, IsMultiTermCaputoSol hk α a b f x₀ x →
        IsMultiOrderCaputoSol (fun _ : Fin N ↦ γ) a b (commensurateRHS p f)
          (commensurateInit N x₀) (fun t j ↦ caputoDerivWithin ((j.1 : ℝ) * γ) a b x t)) := by
  let α' : Fin k → ℝ := fun j ↦ α j / α ⟨0, hk⟩
  have hα'0 : 0 < α' ⟨0, hk⟩ := by simp [α', hα0_pos.ne']
  have hα'_mono : StrictMono α' := fun _ _ h ↦ div_lt_div_of_pos_right (hα_mono h) hα0_pos
  obtain ⟨M, N, hM, hdiv, hN_eq⟩ := exists_common_denom_of_rat hk hα'0 hα'_mono hcomm
  choose p hp using hdiv
  let γ : ℝ := α ⟨0, hk⟩ / (M : ℝ)
  have hγ_pos : 0 < γ := div_pos hα0_pos (Nat.cast_pos.mpr hM)
  have hp_eq (j : Fin k) : α j = (p j : ℝ) * γ := by
    have h1 := (hp j).2; dsimp only [α'] at h1
    rw [div_eq_div_iff hα0_pos.ne' (Nat.cast_ne_zero.mpr hM.ne')] at h1
    dsimp only [γ]; field_simp [Nat.cast_ne_zero.mpr hM.ne']; linarith
  have hN_mul : (N : ℝ) * γ = α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by
    dsimp only [γ]; rw [hN_eq]; dsimp only [α']
    field_simp [Nat.cast_ne_zero.mpr hM.ne', hα0_pos.ne']
  have hN_pos : 1 ≤ N := Nat.cast_pos.mp <|
    pos_of_mul_pos_left (hN_mul ▸ ord_pos hk hα0_pos hα_mono ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
      hγ_pos.le
  have hγ_le : γ ≤ 1 := by
    have h1 : γ ≤ (N : ℝ) * γ := le_mul_of_one_le_left hγ_pos.le (by exact_mod_cast hN_pos)
    linarith
  have hceil_step {j : ℕ} (hj : j < N) :
      Nat.ceil ((j : ℝ) * γ + γ) = Nat.floor ((j : ℝ) * γ) + 1 := by
    have hj_lt : (j : ℝ) * γ < 1 :=
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj) hγ_pos).trans_le (hN_mul ▸ hα_top)
    have hj1_le : (j : ℝ) * γ + γ ≤ 1 := by
      rw [show (j : ℝ) * γ + γ = ((j + 1 : ℕ) : ℝ) * γ by push_cast; ring]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hγ_pos.le).trans
        (hN_mul ▸ hα_top)
    rw [Nat.floor_eq_zero.mpr hj_lt, zero_add, Nat.ceil_eq_iff Nat.one_ne_zero]
    exact ⟨by simpa using add_pos_of_nonneg_of_pos (by positivity) hγ_pos, by simpa using hj1_le⟩
  have heval {t : ℝ} {x : ℝ → ℝ} {w : Fin N → ℝ} {j : Fin N} (hj : ¬ j.1 + 1 < N)
      (hwp : ∀ r (hr : r < N), w ⟨r, hr⟩ = caputoDerivWithin ((r : ℝ) * γ) a b x t) :
      commensurateRHS p f t w j = f t (fun i ↦ if i.1 = 0 then x t
        else caputoDerivWithin (α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩) a b x t) := by
    rw [commensurateRHS_apply, dite_eq_right_of_eq_false (eq_false hj)]; congr 1; ext i
    by_cases hi0 : i.1 = 0; · simp [hi0, j.pos, hwp 0 j.pos]
    · have hi_lt : i.1 - 1 < k - 1 := by have := i.2; omega
      have hlt : (p ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩ : ℝ) * γ < (N : ℝ) * γ := by
        rw [← hp_eq, hN_mul]; exact hα_mono (by simp only [Fin.lt_def]; exact hi_lt)
      have hpl : p ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩ < N :=
        Nat.cast_lt.mp ((mul_lt_mul_iff_of_pos_right hγ_pos).mp hlt)
      simp only [hi0, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hpl),
        hwp (p ⟨i.1 - 1, _⟩) hpl, ← hp_eq]
  refine ⟨N, hN_pos, γ, p, hγ_pos, hγ_le, hN_mul, hp_eq, fun X hX ↦ ?_, fun x hx ↦ ?_⟩
  · let x : ℝ → ℝ := fun t ↦ X t ⟨0, hN_pos⟩
    have hstep (j : ℕ) (hj : j < N) (ic : IsContCaputoDiffOn ((j : ℝ) * γ) a b x)
        (ie : ∀ t ∈ Icc a b, caputoDerivWithin ((j : ℝ) * γ) a b x t = X t ⟨j, hj⟩) :
        IsContCaputoDiffOn (((j + 1 : ℕ) : ℝ) * γ) a b x ∧
          ∀ t ∈ Icc a b, caputoDerivWithin (((j + 1 : ℕ) : ℝ) * γ) a b x t =
            commensurateRHS p f t (X t) ⟨j, hj⟩ := by
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have h0 t (_ : t ∈ Icc a b) : X t ⟨0, hj⟩ = x t := by simpa using (ie t ‹_›).symm
        rw [zero_add, Nat.cast_one, one_mul]
        exact ⟨(hX.isContCaputoDiffOn ⟨0, hj⟩).congr hab h0,
          fun t ht ↦ by rw [caputoDerivWithin_congr hab ht fun s hs ↦ (h0 s hs).symm,
            hX.caputoDerivWithin_eq ht ⟨0, hj⟩]⟩
      · obtain ⟨hc, he⟩ := thm_Cap3_part2 (by positivity) hγ_pos hγ_le (hceil_step hj) hab ic
          ((hX.isContCaputoDiffOn ⟨j, hj⟩).congr hab fun t ht ↦ (ie t ht).symm) fun _ ↦ by
            rw [ie a ⟨le_rfl, hab.le⟩, congrFun hX.at_left ⟨j, hj⟩, commensurateInit_apply,
              ite_eq_right_iff.mpr fun h ↦ absurd h hj_pos.ne']
        have hord : ((j + 1 : ℕ) : ℝ) * γ = (j : ℝ) * γ + γ := by push_cast; ring
        exact ⟨hord ▸ hc, fun t ht ↦ by
          rw [hord, ← he t ht, caputoDerivWithin_congr hab ht ie, hX.caputoDerivWithin_eq ht _]⟩
    have hind : ∀ j (hj : j < N), IsContCaputoDiffOn ((j : ℝ) * γ) a b x ∧
        ∀ t ∈ Icc a b, caputoDerivWithin ((j : ℝ) * γ) a b x t = X t ⟨j, hj⟩ := fun j ↦ by
      induction j with
      | zero => exact fun hj ↦ ⟨by
          rw [Nat.cast_zero, zero_mul, isContCaputoDiffOn_zero_iff]
          exact (hX.isContCaputoDiffOn ⟨0, hj⟩).continuousOn, fun t _ ↦ by simp [x]⟩
      | succ j ih => exact fun hj1 ↦ let ⟨ic, ie⟩ := ih (Nat.lt_of_succ_lt hj1)
        let ⟨hc, he⟩ := hstep j (Nat.lt_of_succ_lt hj1) ic ie
        ⟨hc, fun t ht ↦ by simpa [commensurateRHS_apply, hj1] using he t ht⟩
    obtain ⟨htop_cap, htop_eq⟩ := hstep (N - 1) (Nat.sub_lt hN_pos zero_lt_one)
      (hind _ (Nat.sub_lt hN_pos zero_lt_one)).1 (hind _ (Nat.sub_lt hN_pos zero_lt_one)).2
    rw [show (N - 1 + 1 : ℕ) = N from Nat.sub_add_cancel hN_pos, hN_mul] at htop_cap htop_eq
    have hceil1 : Nat.ceil (α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) = 1 :=
      (Nat.ceil_eq_iff Nat.one_ne_zero).mpr
        ⟨by simp [ord_pos hk hα0_pos hα_mono], by simp [hα_top]⟩
    refine isMultiTermCaputoSol_iff.mpr ⟨htop_cap, fun l hl ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hceil1] at hl; obtain rfl : l = 0 := by omega
      simpa [iteratedDerivWithin_zero, x, commensurateInit_apply] using
        congrFun hX.at_left ⟨0, hN_pos⟩
    · rw [htop_eq t ht]; exact heval (by dsimp; omega) fun r hr ↦ ((hind r hr).2 t ht).symm
  · obtain ⟨hcap_lt, hcap_step⟩ := thm_Cap3_part1
      (ord_pos hk hα0_pos hα_mono ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) hab hx.isContCaputoDiffOn
    have hstep (j : Fin N) (hj_pos : 0 < j.1) := hcap_step ((j.1 : ℝ) * γ) γ
      (mul_pos (Nat.cast_pos.mpr hj_pos) hγ_pos) hγ_pos hγ_le
      (hN_mul ▸ (show (j.1 : ℝ) * γ + γ = ((j.1 + 1 : ℕ) : ℝ) * γ by push_cast; ring) ▸
        mul_le_mul_of_nonneg_right (by exact_mod_cast j.2) hγ_pos.le) (hceil_step j.2)
    refine isMultiOrderCaputoSol_iff.mpr ⟨fun j ↦ ?_, ?_, fun t ht j ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
      · simp only [hj0, Nat.cast_zero, zero_mul, caputoDerivWithin_zero_order]
        rcases Nat.eq_or_lt_of_le hN_pos with hN1 | hN2
        · exact (show γ = α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ by
            rw [← hN_mul, ← hN1, Nat.cast_one, one_mul]) ▸ hx.isContCaputoDiffOn
        · exact (hcap_lt γ hγ_pos (hN_mul ▸ lt_mul_of_one_lt_left hγ_pos
            (by exact_mod_cast hN2))).1
      · exact (hstep j hj_pos).1
    · ext j; rw [commensurateInit_apply]; rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
      · simp only [hj0, Nat.cast_zero, zero_mul, caputoDerivWithin_zero_order, ↓reduceIte]
        simpa using multiTerm_natCast_left hab hx (l := 0)
          (by simpa using ord_pos hk hα0_pos hα_mono ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_pos.ne']
        have hj_lt : (j.1 : ℝ) * γ < α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ :=
          hN_mul ▸ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr j.2) hγ_pos
        exact (hcap_lt ((j.1 : ℝ) * γ) (mul_pos (Nat.cast_pos.mpr hj_pos) hγ_pos) hj_lt).2.2
          fun n hn ↦ by
            have h1 : (n : ℝ) < 1 := hn ▸ hj_lt.trans_le hα_top
            have h0 : n = 0 := Nat.cast_lt (α := ℝ).mp (by simpa using h1) |> Nat.lt_one_iff.mp
            subst h0
            have hzg : (j.1 : ℝ) * γ = 0 := by simpa using hn
            rcases mul_eq_zero.mp hzg with hjz | hgz
            · exact hj_pos.ne' (Nat.cast_eq_zero.mp hjz)
            · exact hγ_pos.ne' hgz
    · have hc : caputoDerivWithin γ a b (fun s ↦ caputoDerivWithin ((j.1 : ℝ) * γ) a b x s) t =
          caputoDerivWithin (((j.1 + 1 : ℕ) : ℝ) * γ) a b x t := by
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos; · simp [hj0]
        · simpa [show (j.1 : ℝ) * γ + γ = ((j.1 + 1 : ℕ) : ℝ) * γ by push_cast; ring] using
            (hstep j hj_pos).2 t ht
      rw [hc]; by_cases hj1 : j.1 + 1 < N
      · rw [commensurateRHS_apply, dite_eq_left_of_eq_true (eq_true hj1)]
      · rw [heval hj1 (fun _ _ ↦ rfl),
          show ((j.1 + 1 : ℕ) : ℝ) * γ = α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ by
            rw [show j.1 + 1 = N by omega, hN_mul], hx.caputoDerivWithin_eq ht]

private lemma iteratedDerivWithin_Icc_eq_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b₁ b₂ : ℝ} (hab₁ : a < b₁) (hle : b₁ ≤ b₂) :
    ∀ (k : ℕ) {g : ℝ → E}, ContDiffOn ℝ k g (Icc a b₂) →
      ∀ t ∈ Icc a b₁,
        iteratedDerivWithin k g (Icc a b₁) t = iteratedDerivWithin k g (Icc a b₂) t
  | 0, _, _, _, _ => by simp [iteratedDerivWithin_zero]
  | k + 1, g, hg, t, ht => by
    have hab₂ : a < b₂ := hab₁.trans_le hle
    have hg1 : ContDiffOn ℝ 1 g (Icc a b₂) := hg.of_le (by exact_mod_cast Nat.succ_pos k)
    have hd_eq : EqOn (derivWithin g (Icc a b₁)) (derivWithin g (Icc a b₂)) (Icc a b₁) :=
      fun s hs ↦ by
        have hhd := (hg1.differentiableOn one_ne_zero s ⟨hs.1, hs.2.trans hle⟩).hasDerivWithinAt
        exact (hhd.mono (Icc_subset_Icc_right hle)).derivWithin
          ((uniqueDiffOn_Icc hab₁).uniqueDiffWithinAt hs)
    have hdg : ContDiffOn ℝ k (derivWithin g (Icc a b₂)) (Icc a b₂) := by
      have hg' : ContDiffOn ℝ ((k : ℕ∞ω) + 1) g (Icc a b₂) := by
        simpa [Nat.cast_add] using hg
      exact hg'.derivWithin (uniqueDiffOn_Icc hab₂) le_rfl
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_succ', iteratedDerivWithin_congr hd_eq ht]
    exact iteratedDerivWithin_Icc_eq_of_le hab₁ hle k hdg t ht

private lemma caputoDerivWithin_Icc_eq_of_le {α a b₁ b₂ : ℝ} {f : ℝ → ℝ}
    (hab₁ : a < b₁) (hle : b₁ ≤ b₂) (hf : IsContCaputoDiffOn α a b₂ f) :
    ∀ t ∈ Icc a b₁, caputoDerivWithin α a b₁ f t = caputoDerivWithin α a b₂ f t := by
  intro t ht
  rcases eq_or_lt_of_le hf.nonneg with rfl | hα_pos
  · simp
  · have hm : 1 ≤ Nat.ceil α := Nat.ceil_pos.mpr hα_pos
    have hpoly : ∀ s, taylorPolyWithin (Nat.ceil α) f a b₁ s =
        taylorPolyWithin (Nat.ceil α) f a b₂ s := fun s ↦ by
      simp only [taylorPolyWithin_def]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ Nat.ceil α - 1 := by have := Finset.mem_range.mp hk; omega
      rw [iteratedDerivWithin_Icc_eq_of_le hab₁ hle k
        (hf.contDiffOn.of_le (Nat.cast_le.mpr hk_le)) a ⟨le_rfl, hab₁.le⟩]
    have hcongr : ∀ s, rlIntegral ((Nat.ceil α : ℝ) - α) a
          (fun u ↦ f u - taylorPolyWithin (Nat.ceil α) f a b₁ u) s =
        rlIntegral ((Nat.ceil α : ℝ) - α) a
          (fun u ↦ f u - taylorPolyWithin (Nat.ceil α) f a b₂ u) s := fun s ↦ by
      simp only [hpoly]
    rw [caputoDerivWithin_def, rlDerivWithin_def, caputoDerivWithin_def, rlDerivWithin_def,
      show rlIntegral ((Nat.ceil α : ℝ) - α) a
          (fun u ↦ f u - taylorPolyWithin (Nat.ceil α) f a b₁ u) =
        rlIntegral ((Nat.ceil α : ℝ) - α) a
          (fun u ↦ f u - taylorPolyWithin (Nat.ceil α) f a b₂ u) from funext hcongr]
    exact iteratedDerivWithin_Icc_eq_of_le hab₁ hle (Nat.ceil α)
      hf.isContRLDiffOn_sub_taylor.contDiffOn_rlIntegral t ht

/-- Left-sided Caputo fractional derivative on $[a, \infty)$ defined via compact restriction to
$[a, \max(a + 1, t + 1)]$. -/
noncomputable def caputoDerivIci (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  caputoDerivWithin α a (max (a + 1) (t + 1)) f t

/-- Definitional unfolding of `caputoDerivIci`. -/
lemma caputoDerivIci_def (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivIci α a f t = caputoDerivWithin α a (max (a + 1) (t + 1)) f t := by rfl

/-- Agreement between `caputoDerivIci` and `caputoDerivWithin` on $[a, b]$ when $f$ is
continuously Caputo $\alpha$-differentiable on every compact $[a, b']$ ($b' > a$). -/
theorem caputoDerivIci_eq_caputoDerivWithin {α a b t : ℝ} {f : ℝ → ℝ}
    (hf : ∀ b' > a, IsContCaputoDiffOn α a b' f) (hab : a < b) (ht : t ∈ Icc a b) :
    caputoDerivIci α a f t = caputoDerivWithin α a b f t := by
  let b₁ : ℝ := max (a + 1) (t + 1)
  let B : ℝ := max b b₁
  have hb₁ : a < b₁ := lt_max_of_lt_left (by linarith)
  have ht₁ : t ∈ Icc a b₁ := ⟨ht.1, le_max_of_le_right (by linarith)⟩
  have h1 := caputoDerivWithin_Icc_eq_of_le hb₁ (le_max_right b b₁)
    (hf B (hab.trans_le (le_max_left b b₁))) t ht₁
  have h2 := caputoDerivWithin_Icc_eq_of_le hab (le_max_left b b₁)
    (hf B (hab.trans_le (le_max_left b b₁))) t ht
  exact h1.trans h2.symm

/-- Infinite-interval $[a, \infty)$ extension of `thm.reduce` (`rem.reduce`(i)). -/
theorem rem_reduce_Ici {k N M : ℕ} (hk : 1 ≤ k) (hM : 0 < M) {α : Fin k → ℝ}
    (hα0_pos : 0 < α ⟨0, hk⟩) (hα0_le : α ⟨0, hk⟩ ≤ 1) (hα_mono : StrictMono α)
    (hα_step : ∀ (j : ℕ) (hj : j + 1 < k), α ⟨j + 1, hj⟩ - α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1)
    (hM_div : ∀ j : Fin k, ∃ p : ℕ, α j = (p : ℝ) / (M : ℝ))
    (hN_eq : (N : ℝ) = (M : ℝ) * α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
    {a : ℝ} {f : ℝ → (Fin k → ℝ) → ℝ} {x₀ : ℕ → ℝ} :
    (∀ X : ℝ → Fin N → ℝ,
      (∀ b > a, IsMultiOrderCaputoSol (fun _ : Fin N ↦ 1 / (M : ℝ)) a b
        (singleTermRHS M α f) (singleTermInit N M x₀) X) →
      ∀ b > a, IsMultiTermCaputoSol hk α a b f x₀ (fun t ↦ X t ⟨0, Nat.cast_pos.mp
        (hN_eq ▸ mul_pos (Nat.cast_pos.mpr hM)
          (hα0_pos.trans_le (hα_mono.monotone (Fin.le_def.mpr (Nat.zero_le _)))))⟩)) ∧
    (∀ x : ℝ → ℝ, (∀ b > a, IsMultiTermCaputoSol hk α a b f x₀ x) →
      ∀ b > a, IsMultiOrderCaputoSol (fun _ : Fin N ↦ 1 / (M : ℝ)) a b
        (singleTermRHS M α f) (singleTermInit N M x₀)
        (fun t j ↦ caputoDerivIci ((j.1 : ℝ) * (1 / (M : ℝ))) a x t)) := by
  have hN_pos := singleTermDim_pos hk hM hα0_pos hα_mono hN_eq
  refine ⟨fun X hX b hab ↦ thm_reduce_forward hk hM hα0_pos hα0_le hα_mono hα_step hM_div hN_eq
    hab (hX b hab), fun x hx b hab ↦ ?_⟩
  let γ : ℝ := 1 / (M : ℝ)
  have hα_top : α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = (N : ℝ) * γ := by
    dsimp only [γ]; rw [hN_eq]; field_simp [Nat.cast_ne_zero.mpr hM.ne']
  have hγ_pos : 0 < γ := div_pos one_pos (Nat.cast_pos.mpr hM)
  have hbwd := thm_reduce_backward hk hM hα0_pos hα0_le hα_mono hα_step hM_div hN_eq hab (hx b hab)
  have hdiff : ∀ j : Fin N, ∀ b' > a,
      IsContCaputoDiffOn ((j.1 : ℝ) * γ) a b' x := fun j b' hb' ↦ by
    have hcap := (thm_Cap3_part1 (ord_pos hk hα0_pos hα_mono _) hb'
      (hx b' hb').isContCaputoDiffOn).1
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · rw [hj0, Nat.cast_zero, zero_mul, isContCaputoDiffOn_zero_iff]
      exact (hx b' hb').continuousOn
    · have hj_lt : (j.1 : ℝ) * γ < α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ :=
        hα_top ▸ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr j.2) hγ_pos
      exact (hcap ((j.1 : ℝ) * γ)
        (mul_pos (Nat.cast_pos.mpr hj_pos) hγ_pos) hj_lt).1
  have heq (j : Fin N) : EqOn (fun t ↦ caputoDerivWithin ((j.1 : ℝ) * γ) a b x t)
      (fun t ↦ caputoDerivIci ((j.1 : ℝ) * γ) a x t) (Icc a b) := fun t ht ↦
    (caputoDerivIci_eq_caputoDerivWithin (hdiff j) hab ht).symm
  refine isMultiOrderCaputoSol_iff.mpr ⟨fun j ↦ (hbwd.isContCaputoDiffOn j).congr hab (heq j),
    ?_, fun t ht j ↦ ?_⟩
  · ext j; exact (heq j ⟨le_rfl, hab.le⟩).symm.trans (congrFun hbwd.at_left j)
  · rw [caputoDerivWithin_congr hab ht (heq j).symm, hbwd.caputoDerivWithin_eq ht j]
    congr 1; ext i; exact heq i ht

/-- Infinite-interval $[a, \infty)$ extension of `thm.reduce1` (`rem.reduce`(i)). -/
theorem rem_reduce1_Ici {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα0_pos : 0 < α ⟨0, hk⟩) (hα0_le : α ⟨0, hk⟩ ≤ 1) (hα_mono : StrictMono α)
    (hα_step : ∀ (j : ℕ) (hj : j + 1 < k), α ⟨j + 1, hj⟩ - α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1)
    (hα_no_int : ∀ (j : ℕ) (hj : j + 1 < k) (m : ℕ),
      ¬ (α ⟨j, Nat.lt_of_succ_lt hj⟩ < (m : ℝ) ∧ (m : ℝ) < α ⟨j + 1, hj⟩))
    {a : ℝ} {f : ℝ → (Fin k → ℝ) → ℝ} {x₀ : ℕ → ℝ} :
    (∀ x : ℝ → ℝ, (∀ b > a, IsMultiTermCaputoSol hk α a b f x₀ x) →
      ∀ b > a, IsMultiOrderCaputoSol (multiOrderSteps α) a b (multiOrderRHS f)
        (multiOrderInit α x₀) (fun t j ↦ if j.1 = 0 then x t
          else caputoDerivIci (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a x t)) ∧
    (∀ X : ℝ → Fin k → ℝ,
      (∀ b > a, IsMultiOrderCaputoSol (multiOrderSteps α) a b (multiOrderRHS f)
        (multiOrderInit α x₀) X) →
      ∀ b > a, IsMultiTermCaputoSol hk α a b f x₀ (fun t ↦ X t ⟨0, hk⟩)) := by
  refine ⟨fun x hx b hab ↦ ?_, fun X hX b hab ↦ thm_reduce1_backward hk hα0_pos hα0_le hα_mono
    hα_step hα_no_int hab (hX b hab)⟩
  have hfwd := thm_reduce1_forward hk hα0_pos hα0_le hα_mono hα_step hα_no_int hab (hx b hab)
  have heq (j : Fin k) : EqOn (fun t ↦ if j.1 = 0 then x t
        else caputoDerivWithin (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a b x t)
      (fun t ↦ if j.1 = 0 then x t
        else caputoDerivIci (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a x t) (Icc a b) :=
    fun t ht ↦ by
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
      · simp [hj0]
      · simp only [hj_pos.ne', ↓reduceIte]
        have hdiff : ∀ b' > a,
            IsContCaputoDiffOn (α ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a b' x :=
          fun b' hb' ↦ ((thm_Cap3_part1 (ord_pos hk hα0_pos hα_mono _) hb'
            (hx b' hb').isContCaputoDiffOn).1 _ (ord_pos hk hα0_pos hα_mono _)
              (hα_mono (by simp only [Fin.lt_def]; omega))).1
        exact (caputoDerivIci_eq_caputoDerivWithin hdiff hab ht).symm
  refine isMultiOrderCaputoSol_iff.mpr ⟨fun j ↦ (hfwd.isContCaputoDiffOn j).congr hab (heq j),
    ?_, fun t ht j ↦ ?_⟩
  · ext j; exact (heq j ⟨le_rfl, hab.le⟩).symm.trans (congrFun hfwd.at_left j)
  · rw [caputoDerivWithin_congr hab ht (heq j).symm, hfwd.caputoDerivWithin_eq ht j]
    congr 1; ext i; exact heq i ht

/-! ### 6. General Multi-Term Existence and Uniqueness (`thm.reduce2`) -/

/-- General multi-term Caputo existence and uniqueness (Theorem 17, `\label{thm.reduce2}`) for
$0 < \alpha_0 \le 1$, $\alpha_0 < \dots < \alpha_{k-1}$, $\alpha_{j+1} - \alpha_j \le 1$. -/
theorem thm_reduce2 {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα0_pos : 0 < α ⟨0, hk⟩) (hα0_le : α ⟨0, hk⟩ ≤ 1) (hα_mono : StrictMono α)
    (hα_step : ∀ (j : ℕ) (hj : j + 1 < k), α ⟨j + 1, hj⟩ - α ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1)
    {a b : ℝ} (hab : a < b) {f : ℝ → (Fin k → ℝ) → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_lip : ∃ L : ℝ, ∀ t ∈ Icc a b, ∀ y z : Fin k → ℝ, |f t y - f t z| ≤ L * ‖y - z‖)
    (x₀ : ℕ → ℝ) :
    (∃ x : ℝ → ℝ, IsMultiTermCaputoSol hk α a b f x₀ x) ∧
      (∀ x₁ x₂ : ℝ → ℝ, IsMultiTermCaputoSol hk α a b f x₀ x₁ →
        IsMultiTermCaputoSol hk α a b f x₀ x₂ → EqOn x₁ x₂ (Icc a b)) := by
  classical
  let topOrd := α ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have hm1_lt : ((Nat.ceil topOrd - 1 : ℕ) : ℝ) < topOrd := by
    by_contra hle; have h1 := Nat.ceil_le.mpr (not_lt.mp hle)
    have h2 : 1 ≤ Nat.ceil topOrd := Nat.ceil_pos.mpr (ord_pos hk hα0_pos hα_mono _); omega
  let S := Finset.univ.image α ∪ (Finset.Icc 1 (Nat.ceil topOrd - 1)).image (Nat.cast : ℕ → ℝ)
  have hS_mem (i : Fin k) : α i ∈ S := Finset.mem_union_left _ (by simp)
  let k' := S.card; have hk' : 1 ≤ k' := Finset.Nonempty.card_pos ⟨_, hS_mem ⟨0, hk⟩⟩
  let α' : Fin k' → ℝ := S.orderEmbOfFin rfl
  have hα'_mono : StrictMono α' := (S.orderEmbOfFin rfl).strictMono
  have hS_range : (S : Set ℝ) = Set.range α' := (Finset.range_orderEmbOfFin S rfl).symm
  have hS_le (s : ℝ) (hs : s ∈ S) : s ≤ topOrd := by
    rcases Finset.mem_union.mp hs with hs | hs <;> obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs
    · exact hα_mono.monotone (by simp only [Fin.le_def]; omega)
    · exact ((Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans_lt hm1_lt).le
  have hα'0_eq : α' ⟨0, hk'⟩ = α ⟨0, hk⟩ := by
    obtain ⟨_, hj₀⟩ := Set.mem_range.mp (hS_range ▸ Finset.mem_coe.mpr (hS_mem ⟨0, hk⟩))
    refine le_antisymm (hj₀ ▸ hα'_mono.monotone (by simp [Fin.le_def])) ?_
    rcases Finset.mem_union.mp (Finset.orderEmbOfFin_mem S rfl ⟨0, hk'⟩) with hs | hs <;>
      obtain ⟨m, hm, hm'⟩ := Finset.mem_image.mp hs <;> dsimp only [α'] <;> rw [← hm'] <;>
      [exact hα_mono.monotone (by simp [Fin.le_def]);
        exact hα0_le.trans (by exact_mod_cast (Finset.mem_Icc.mp hm).1)]
  have hα'_top_eq : α' ⟨k' - 1, Nat.sub_lt hk' zero_lt_one⟩ = topOrd := by
    obtain ⟨_, hj₁⟩ := Set.mem_range.mp (hS_range ▸ Finset.mem_coe.mpr (hS_mem ⟨k - 1, _⟩))
    refine le_antisymm (hS_le _ (Finset.orderEmbOfFin_mem S rfl _)) ?_
    dsimp only [topOrd]; rw [← hj₁]; exact hα'_mono.monotone (by simp only [Fin.le_def]; omega)
  have hS_no_bet (j : ℕ) (hj : j + 1 < k') (s : ℝ) (hs : s ∈ S) :
      ¬ (α' ⟨j, Nat.lt_of_succ_lt hj⟩ < s ∧ s < α' ⟨j + 1, hj⟩) := fun ⟨hlo, hhi⟩ ↦ by
    obtain ⟨r, rfl⟩ := Set.mem_range.mp (hS_range ▸ Finset.mem_coe.mpr hs)
    have h1 : j < r.1 := hα'_mono.lt_iff_lt.mp hlo
    have h2 : r.1 < j + 1 := hα'_mono.lt_iff_lt.mp hhi; omega
  have hα'_step (j : ℕ) (hj : j + 1 < k') :
      α' ⟨j + 1, hj⟩ - α' ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1 := by
    let A := Finset.univ.filter fun i : Fin k ↦ α i ≤ α' ⟨j, Nat.lt_of_succ_lt hj⟩
    have hne : A.Nonempty := ⟨⟨0, hk⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hα'0_eq ▸ hα'_mono.monotone (by simp [Fin.le_def])⟩⟩
    let im := A.max' hne; have him_le : α im ≤ _ := (Finset.mem_filter.mp (A.max'_mem hne)).2
    have hi1 : im.1 + 1 < k := Classical.byContradiction fun hge ↦ by
      have him1 : im.1 = k - 1 := by have := im.2; omega
      rw [show im = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ from Fin.ext him1] at him_le
      exact lt_irrefl topOrd
        (him_le.trans_lt (hα'_top_eq ▸ hα'_mono (by simp only [Fin.lt_def]; omega)))
    have hlt_n : α' ⟨j, Nat.lt_of_succ_lt hj⟩ < α ⟨im.1 + 1, hi1⟩ := not_le.mp fun hle ↦ by
      have hm := Finset.le_max' A _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      simp only [Fin.le_def] at hm; omega
    linarith [hα_step im.1 hi1, show α ⟨im.1, Nat.lt_of_succ_lt hi1⟩ ≤ _ from him_le,
      show α' ⟨j + 1, hj⟩ ≤ α ⟨im.1 + 1, hi1⟩ from
        not_lt.mp fun hgt ↦ hS_no_bet j hj _ (hS_mem ⟨im.1 + 1, hi1⟩) ⟨hlt_n, hgt⟩]
  have hα'_no_int (j : ℕ) (hj : j + 1 < k') (n : ℕ) :
      ¬ (α' ⟨j, Nat.lt_of_succ_lt hj⟩ < (n : ℝ) ∧ (n : ℝ) < α' ⟨j + 1, hj⟩) := fun ⟨hlo, hhi⟩ ↦
    hS_no_bet j hj n (Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr
      ⟨Nat.cast_pos.mp ((ord_pos hk' (hα'0_eq.symm ▸ hα0_pos) hα'_mono _).trans hlo),
        Nat.le_sub_one_of_lt <| Nat.cast_lt.mp ((hhi.trans_le (hS_le _
          (Finset.orderEmbOfFin_mem S rfl _))).trans_le (Nat.le_ceil topOrd))⟩, rfl⟩) ⟨hlo, hhi⟩
  have hα_in (i : Fin k) : ∃ p : Fin k', α' p = α i :=
    Set.mem_range.mp (hS_range ▸ Finset.mem_coe.mpr (hS_mem i))
  let mapIdx : Fin k → Fin k' := fun i ↦ if i.1 = 0 then ⟨0, hk'⟩ else
    let p := Classical.choose (hα_in ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩)
    if hp : p.1 + 1 < k' then ⟨p.1 + 1, hp⟩ else ⟨0, hk'⟩
  let f' : ℝ → (Fin k' → ℝ) → ℝ := fun t y' ↦ f t (fun i ↦ y' (mapIdx i))
  have hsol_iff (x : ℝ → ℝ) :
      IsMultiTermCaputoSol hk α a b f x₀ x ↔ IsMultiTermCaputoSol hk' α' a b f' x₀ x := by
    have hrhs (t : ℝ) : f' t (fun j ↦ if j.1 = 0 then x t else caputoDerivWithin
        (α' ⟨j.1 - 1, (Nat.sub_le _ _).trans_lt j.2⟩) a b x t) = f t (fun i ↦ if i.1 = 0 then
        x t else caputoDerivWithin (α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩) a b x t) := by
      dsimp only [f']; congr 1; ext i; rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
      · simp [mapIdx, hi0]
      · let p := Classical.choose (hα_in ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩)
        have hidxp : α' p = α ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩ :=
          Classical.choose_spec (hα_in ⟨i.1 - 1, (Nat.sub_le _ _).trans_lt i.2⟩)
        have hp1 : p.1 + 1 < k' := Nat.add_lt_of_lt_sub <| hα'_mono.lt_iff_lt.mp <|
          hα'_top_eq ▸ (show α' p < topOrd from
            hidxp.symm ▸ hα_mono (by simp only [Fin.lt_def]; have := i.2; omega))
        rw [show mapIdx i = ⟨p.1 + 1, hp1⟩ by simp [mapIdx, hi_pos.ne', p, hp1]]
        simp [hi_pos.ne', hidxp]
    rw [isMultiTermCaputoSol_iff, isMultiTermCaputoSol_iff, hα'_top_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun t ht ↦ hrhs t ▸ h3 t ht⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun t ht ↦ (hrhs t).symm ▸ h3 t ht⟩⟩
  obtain ⟨hc, hl⟩ := shiftSysRHS_cont_lip hf_cont hf_lip (fun _ ↦ true) mapIdx (multiOrderRHS f')
    fun _ _ _ ↦ by rw [multiOrderRHS_apply]; simp [f']
  have h0p := hα'0_eq.symm ▸ hα0_pos; have h0l := hα'0_eq.symm ▸ hα0_le
  obtain ⟨⟨X', hX'⟩, hX'_uniq⟩ := existsUnique_isMultiOrderCaputoSol (x₀ := multiOrderInit α' x₀)
    hab (multiOrderSteps_mem_Ioc hk' h0p h0l hα'_mono hα'_step) hc hl
  have hfwd {x} (hx : IsMultiTermCaputoSol hk α a b f x₀ x) :=
    thm_reduce1_forward hk' h0p h0l hα'_mono hα'_step hα'_no_int hab ((hsol_iff _).mp hx)
  refine ⟨⟨fun t ↦ X' t ⟨0, hk'⟩, (hsol_iff _).mpr
    (thm_reduce1_backward hk' h0p h0l hα'_mono hα'_step hα'_no_int hab hX')⟩,
    fun x₁ x₂ hx₁ hx₂ t ht ↦ congrFun (hX'_uniq _ _ (hfwd hx₁) (hfwd hx₂) ht) ⟨0, hk'⟩⟩

end Papers.arxiv_2107_08914
