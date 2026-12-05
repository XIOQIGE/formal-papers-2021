module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Czornik, Evgenii Makarov, Michal
   Niezabitowski, Svetlana Popova, Vasilii Zaitsev, "Lyapunov spectra behavior for linear
   discrete-time systems under small perturbations", arXiv:2106.14691 (v1),
   https://arxiv.org/abs/2106.14691, DOI: https://doi.org/10.1109/ACCESS.2022.3189566. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LyapunovSpectrum.Perturbation
public import Papers.arxiv_2106_14691.Splitness

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.PNat.Interval
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Perturbation of Lyapunov Exponents for Splitted Systems: Stability and Openness

Formalization under standard Lean axioms of the main spectral perturbation theorem, spectral
instability of non-normal splitted fundamental systems, and spectral openness and local
assignability for non-multiple splitted systems, following Sections 5 (``) and 6
(``) of Czornik, Makarov, Niezabitowski, Popova, and Zaitsev (`arXiv:2106.14691v1`).

## Main declarations

- `Papers.arxiv_2106_14691.exists_multPert_lyapExp_eq_add`: arbitrary small prescribed shifts of
  the upper Lyapunov exponents of a splitted fundamental system of solutions via small admissible
  multiplicative perturbations.
- `Papers.arxiv_2106_14691.not_isLyapSpectrumStable_of_isSplittedFSS_not_normal`: spectral
  instability of any Lyapunov system admitting a non-normal splitted fundamental system.
- `Papers.arxiv_2106_14691.isNormalFSS_of_isLyapSpectrumStable_of_isSplittedFSS`: normality of
  every splitted fundamental system of a spectrally stable Lyapunov system.
- `Papers.arxiv_2106_14691.isLyapSpectrumOpen_of_isSplitted_of_strictMono`: openness of the
  Lyapunov spectrum for splitted systems with pairwise distinct Lyapunov exponents.
- `Papers.arxiv_2106_14691.isLyapSpectrumLocallyAssignable_of_isSplitted_of_strictMono`: local
  assignability of the Lyapunov spectrum under small multiplicative controls for splitted systems
  with pairwise distinct Lyapunov exponents.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.14691v1`), Section 5
(``, Theorem `\ref{T6}`, lines 1100–1354) and Section 6 (``, Theorem
`\ref{T7}`, Corollary `\ref{sled}`, Theorem `\ref{newtheor2}`, and Corollary to Definition
`\ref{lokupr}`, lines 1358–1530).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2106_14691

section CalculusAndSequenceHelpers

private lemma exp_bounds_on_Icc {L₁ : ℝ} (hL₁_pos : 0 < L₁) (hL₁_lt : L₁ < 1) :
    let δ₁ : ℝ := Real.log (L₁ + 1) / 2
    let L : ℝ := L₁ / δ₁
    0 < δ₁ ∧ 2 ≤ L ∧ Real.exp δ₁ ≤ 2 ∧
      (∀ τ ∈ Set.Icc (-δ₁) δ₁, |Real.exp τ - 1| ≤ L₁ ∧ |Real.exp τ - 1| ≤ L * |τ|) := by
  intro δ₁ L
  have h1L₁ : 1 < L₁ + 1 := by linarith
  have hlog_pos : 0 < Real.log (L₁ + 1) := Real.log_pos h1L₁
  have hδ₁_pos : 0 < δ₁ := half_pos hlog_pos
  have hlog_le : Real.log (L₁ + 1) ≤ L₁ := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < L₁ + 1)
  have h2δ₁ : 2 * δ₁ = Real.log (L₁ + 1) := by
    dsimp [δ₁]; exact mul_div_cancel₀ _ two_ne_zero
  have h2L : 2 ≤ L := by
    rw [le_div_iff₀ hδ₁_pos, h2δ₁]; exact hlog_le
  have hexp_2δ₁ : Real.exp (2 * δ₁) = L₁ + 1 := by
    rw [h2δ₁, Real.exp_log (by linarith)]
  have hexp_δ₁ : Real.exp δ₁ ≤ 2 := by
    have h1 : Real.exp δ₁ ≤ Real.exp (2 * δ₁) :=
      Real.exp_le_exp.mpr (show δ₁ ≤ 2 * δ₁ by linarith)
    linarith
  refine ⟨hδ₁_pos, h2L, hexp_δ₁, fun τ hτ ↦ ⟨?_, ?_⟩⟩
  · rw [abs_le]
    have hup : Real.exp τ - 1 ≤ L₁ := by
      have h1 : Real.exp τ ≤ Real.exp δ₁ := Real.exp_le_exp.mpr hτ.2
      have h2 : Real.exp δ₁ ≤ L₁ + 1 :=
        (Real.exp_le_exp.mpr (show δ₁ ≤ 2 * δ₁ by linarith)).trans_eq hexp_2δ₁
      linarith
    have hlo : -L₁ ≤ Real.exp τ - 1 := by
      have h1 : Real.exp (-δ₁) ≤ Real.exp τ := Real.exp_le_exp.mpr hτ.1
      have h2 : (L₁ + 1)⁻¹ ≤ Real.exp (-δ₁) := by
        rw [Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos δ₁)
          ((Real.exp_le_exp.mpr (show δ₁ ≤ 2 * δ₁ by linarith)).trans_eq hexp_2δ₁)
      have h3 : 1 - (L₁ + 1)⁻¹ = L₁ / (L₁ + 1) := by field_simp; ring
      have h4 : L₁ / (L₁ + 1) ≤ L₁ := div_le_self hL₁_pos.le (by linarith)
      linarith
    exact ⟨hlo, hup⟩
  · rcases le_total τ 0 with hneg | hpos
    · have h1 : 1 - Real.exp τ ≤ -τ := by linarith [Real.add_one_le_exp τ]
      have h2 : |Real.exp τ - 1| = 1 - Real.exp τ := by
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hneg)), neg_sub]
      rw [h2, abs_of_nonpos hneg]
      exact h1.trans (le_mul_of_one_le_left (neg_nonneg.mpr hneg) (by linarith))
    · have h1 : 1 - Real.exp (-τ) ≤ τ := by linarith [Real.add_one_le_exp (-τ)]
      have h2 : Real.exp τ - 1 = Real.exp τ * (1 - Real.exp (-τ)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 : |Real.exp τ - 1| = Real.exp τ - 1 :=
        abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hpos))
      have hexp_τ : Real.exp τ ≤ L := (Real.exp_le_exp.mpr hτ.2).trans (hexp_δ₁.trans h2L)
      rw [h3, h2, abs_of_nonneg hpos]
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos τ).le).trans
        (mul_le_mul_of_nonneg_right hexp_τ hpos)

private lemma strictMono_pnat_tendsto_atTop {k : ℕ+ → ℕ+} (hk : StrictMono k) :
    Tendsto k atTop atTop := by
  have hle : ∀ n : ℕ+, (n : ℕ) ≤ (k n : ℕ) := fun n ↦ by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (n : ℕ) = m + 1 := ⟨(n : ℕ) - 1, by have := n.pos; omega⟩
    induction m generalizing n with
    | zero => rw [hm]; exact (k n).pos
    | succ m ih =>
      let n' : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
      have hn' : (n' : ℕ) = m + 1 := rfl
      have hkn : (k n' : ℕ) < (k n : ℕ) := hk (by change (n' : ℕ) < (n : ℕ); omega)
      have ih' := ih n' hn'; omega
  exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ hn.trans (hle n)⟩

private lemma tendsto_const_div_pnat_zero (c : ℝ) :
    Tendsto (fun n : ℕ+ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop <| tendsto_atTop_atTop.mpr fun r ↦
    let ⟨k, hk⟩ := exists_nat_gt r
    ⟨⟨k + 1, Nat.succ_pos k⟩, fun _ hn ↦
      (hk.trans (by exact_mod_cast Nat.lt_succ_self k)).le.trans (Nat.cast_le.mpr hn)⟩

private lemma exists_strictMono_tendsto_limsup_unit {u : ℕ+ → ℝ}
    (hbound : ∀ n : ℕ+, 0 ≤ u n ∧ u n ≤ 1) :
    ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧
      Tendsto (fun n : ℕ+ ↦ u (φ n)) atTop (𝓝 (Filter.limsup u atTop)) := by
  classical
  set L : ℝ := Filter.limsup u atTop
  have hu_le : atTop.IsBoundedUnder (· ≤ ·) u :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ (hbound n).2)⟩
  have hu_ge : atTop.IsBoundedUnder (· ≥ ·) u :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ (hbound n).1)⟩
  have hstep : ∀ (n : ℕ) (cur : ℕ+),
      ∃ j : ℕ+, cur + 1 ≤ j ∧ |u j - L| < 1 / ((n : ℝ) + 1) := fun n cur ↦ by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos n)
    have hfr_abs : ∃ᶠ j in atTop, |u j - L| < 1 / ((n : ℝ) + 1) :=
      ((frequently_lt_of_lt_limsup (u := u) hu_ge.isCoboundedUnder_le
        (sub_lt_self L hε)).and_eventually
        (eventually_lt_of_limsup_lt (u := u) (lt_add_of_pos_right L hε) hu_le)).mono
        fun _ ⟨h1, h2⟩ ↦ abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    exact (hfr_abs.and_eventually (eventually_ge_atTop (cur + 1))).exists.elim
      fun j ⟨habs, hj_ge⟩ ↦ ⟨j, hj_ge, habs⟩
  let ψ : ℕ → ℕ+ := Nat.rec (Classical.choose (hstep 0 1))
    fun n prev ↦ Classical.choose (hstep (n + 1) prev)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
    lt_of_lt_of_le (by change (ψ n : ℕ) < (ψ n : ℕ) + 1; omega)
      (Classical.choose_spec (hstep (n + 1) (ψ n))).1
  let φ : ℕ+ → ℕ+ := fun n ↦ ψ ((n : ℕ) - 1)
  have hsub1 : StrictMono (fun n : ℕ+ ↦ (n : ℕ) - 1) := fun x y hxy ↦ by
    dsimp only; have hx := x.pos; have hxy' : (x : ℕ) < (y : ℕ) := hxy; omega
  refine ⟨φ, hψ_mono.comp hsub1, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨⟨N + 1, Nat.succ_pos N⟩, fun n hn ↦ ?_⟩
  have hn' : N + 1 ≤ (n : ℕ) := hn
  have hdiv_le : 1 / ((((n : ℕ) - 1 : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (Nat.cast_add_one_pos N)
      (by exact_mod_cast (by omega : N + 1 ≤ (n : ℕ) - 1 + 1))
  have hub : |u (ψ ((n : ℕ) - 1)) - L| < 1 / ((((n : ℕ) - 1 : ℕ) : ℝ) + 1) := by
    cases h : (n : ℕ) - 1 with
    | zero => exact (Classical.choose_spec (hstep 0 1)).2
    | succ m => exact (Classical.choose_spec (hstep (m + 1) (ψ m))).2
  rw [Real.dist_eq]; exact hub.trans (hdiv_le.trans_lt hN)

private lemma limsup_le_of_tendsto_abs_sub {α : Type*} {f : Filter α}
    {u v : α → ℝ} (h : ∀ ε > 0, ∀ᶠ n in f, |v n - u n| ≤ ε) :
    Filter.limsup v f ≤ Filter.limsup u f := by
  have hshift : ∀ {p q : α → ℝ} {a ε : ℝ}, (∀ᶠ n in f, |q n - p n| ≤ ε) →
      (∀ᶠ n in f, p n ≤ a) → ∀ᶠ n in f, q n ≤ a + ε := fun hqp hp ↦ by
    filter_upwards [hp, hqp] with n h1 h2; linarith [(abs_le.mp h2).2]
  have hsub' : ∀ ε > 0, ∀ᶠ n in f, |u n - v n| ≤ ε := fun ε hε ↦ by
    filter_upwards [h ε hε] with n hn; rwa [abs_sub_comm]
  rw [Filter.limsup_eq, Filter.limsup_eq]
  set Su : Set ℝ := { a : ℝ | ∀ᶠ n in f, u n ≤ a }
  set Sv : Set ℝ := { a : ℝ | ∀ᶠ n in f, v n ≤ a }
  have hne : Su.Nonempty ↔ Sv.Nonempty :=
    ⟨fun ⟨a, ha⟩ ↦ ⟨a + 1, hshift (h 1 zero_lt_one) ha⟩,
     fun ⟨a, ha⟩ ↦ ⟨a + 1, hshift (hsub' 1 zero_lt_one) ha⟩⟩
  have hbdd : BddBelow Su ↔ BddBelow Sv :=
    ⟨fun ⟨b, hb⟩ ↦ ⟨b - 1, fun a ha ↦ by linarith [hb (hshift (hsub' 1 zero_lt_one) ha)]⟩,
     fun ⟨b, hb⟩ ↦ ⟨b - 1, fun a ha ↦ by linarith [hb (hshift (h 1 zero_lt_one) ha)]⟩⟩
  by_cases hcond : Su.Nonempty ∧ BddBelow Su
  · exact le_csInf hcond.1 fun a ha ↦ le_of_forall_pos_le_add fun ε hε ↦
      csInf_le (hbdd.mp hcond.2) (hshift (h ε hε) ha)
  · have hnotv : ¬ (Sv.Nonempty ∧ BddBelow Sv) := fun hv ↦ hcond ⟨hne.mpr hv.1, hbdd.mpr hv.2⟩
    have hsInf_eq : ∀ {S : Set ℝ}, ¬ (S.Nonempty ∧ BddBelow S) → sInf S = 0 := fun {S} hS ↦
      (not_and_or.mp hS).elim
        (fun h1 ↦ by rw [Set.not_nonempty_iff_eq_empty.mp h1, Real.sInf_empty])
        Real.sInf_of_not_bddBelow
    rw [hsInf_eq hcond, hsInf_eq hnotv]

private lemma limsup_eq_of_tendsto_abs_sub {α : Type*} {f : Filter α}
    {u v : α → ℝ} (h : ∀ ε > 0, ∀ᶠ n in f, |v n - u n| ≤ ε) :
    Filter.limsup v f = Filter.limsup u f :=
  le_antisymm (limsup_le_of_tendsto_abs_sub h)
    (limsup_le_of_tendsto_abs_sub fun ε hε ↦ by
      filter_upwards [h ε hε] with n hn; rwa [abs_sub_comm])

private lemma card_Icc_pnat (m : ℕ+) : (Finset.Icc (1 : ℕ+) m).card = (m : ℕ) := by
  have hnat : (Finset.Icc (1 : ℕ) (m : ℕ)).card = (m : ℕ) := by simp
  rw [← hnat]
  exact Finset.card_bij (fun j _ ↦ (j : ℕ))
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨j.pos, (Finset.mem_Icc.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun n hn ↦ ⟨⟨n, (Finset.mem_Icc.mp hn).1⟩, Finset.mem_Icc.mpr
      ⟨Subtype.mk_le_mk.mpr (Finset.mem_Icc.mp hn).1,
       Subtype.mk_le_mk.mpr (Finset.mem_Icc.mp hn).2⟩, rfl⟩)

private lemma card_Ico_one_pnat (m : ℕ+) : (Finset.Ico (1 : ℕ+) m).card = (m : ℕ) - 1 := by
  have hnat : (Finset.Ico (1 : ℕ) (m : ℕ)).card = (m : ℕ) - 1 := by simp
  rw [← hnat]
  exact Finset.card_bij (fun j _ ↦ (j : ℕ))
    (fun j hj ↦ Finset.mem_Ico.mpr ⟨j.pos, (Finset.mem_Ico.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun n hn ↦ ⟨⟨n, (Finset.mem_Ico.mp hn).1⟩, Finset.mem_Ico.mpr
      ⟨Subtype.mk_le_mk.mpr (Finset.mem_Ico.mp hn).1,
       Subtype.mk_lt_mk.mpr (Finset.mem_Ico.mp hn).2⟩, rfl⟩)

private lemma anglePrefixFreq_mono_gamma {s : ℕ}
    (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) (i : Fin s) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    (k σ : ℕ+) : anglePrefixFreq Φ i γ₂ k σ ≤ anglePrefixFreq Φ i γ₁ k σ := by
  classical
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun j hj ↦ ?_))
    (Nat.cast_nonneg _)
  rw [mem_anglePrefixFinset_iff] at hj ⊢
  exact ⟨hj.1, hγ.trans hj.2⟩

private lemma anglePrefixFreq_bounds {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (γ : ℝ) (k σ : ℕ+) :
    0 ≤ anglePrefixFreq Φ i γ k σ ∧ anglePrefixFreq Φ i γ k σ ≤ 1 := by
  classical
  refine ⟨by rw [anglePrefixFreq_def]; positivity, ?_⟩
  rw [anglePrefixFreq_def, anglePrefixCount_def, div_le_one (Nat.cast_pos.mpr k.pos)]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_Icc_pnat k)

private lemma isLyapunovSeq_mul {s : ℕ} {X Y : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hX : Dynamics.IsLyapunovSeq X) (hY : Dynamics.IsLyapunovSeq Y) :
    Dynamics.IsLyapunovSeq (fun n ↦ X n * Y n) := by
  refine ⟨fun n ↦ (hX.1 n).mul (hY.1 n), ?_, ?_⟩
  · obtain ⟨MX, hMX⟩ := hX.2.1
    obtain ⟨MY, hMY⟩ := hY.2.1
    have hMX_nn : 0 ≤ MX := (norm_nonneg (X 1)).trans (hMX ⟨1, rfl⟩)
    refine ⟨MX * MY, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (Matrix.l2_opNorm_mul (X n) (Y n)).trans
      (mul_le_mul (hMX ⟨n, rfl⟩) (hMY ⟨n, rfl⟩) (norm_nonneg (Y n)) hMX_nn)
  · obtain ⟨MX, hMX⟩ := hX.2.2
    obtain ⟨MY, hMY⟩ := hY.2.2
    have hMY_nn : 0 ≤ MY := (norm_nonneg (Y 1)⁻¹).trans (hMY ⟨1, rfl⟩)
    refine ⟨MY * MX, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Matrix.mul_inv_rev]
    exact (Matrix.l2_opNorm_mul (Y n)⁻¹ (X n)⁻¹).trans
      (mul_le_mul (hMY ⟨n, rfl⟩) (hMX ⟨n, rfl⟩) (norm_nonneg (X n)⁻¹) hMY_nn)

end CalculusAndSequenceHelpers

section ProjectionsAndPerturbedTrajectories

private lemma not_isSplittedFSS_of_eq_one {s : ℕ} (hs : s = 1)
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    (hsp : IsSplittedFSS Φ) : False := by
  subst hs
  obtain ⟨_, hσ⟩ := (isSplittedFSS_iff_forall_brokenAway hA hΦ).mp hsp 0
  obtain ⟨γ, hγ, k, _, _, ρ, hρ, htend⟩ := isSigmaBrokenAway_of_isSigmaBrokenAway hA hΦ hσ 1
  have hzero : ∀ m : ℕ+, anglePrefixFreq Φ 0 γ m 1 = 0 := fun m ↦ by
    classical
    have hempty : anglePrefixFinset Φ 0 γ m 1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro j hj; rw [mem_anglePrefixFinset_iff] at hj
      have hsub : fssSpanExcept Φ 0 (j * 1) = ⊥ := by
        rw [fssSpanExcept_def, eq_bot_iff, Submodule.span_le]
        rintro _ ⟨⟨r, hr⟩, rfl⟩; exact False.elim (hr (Subsingleton.elim r 0))
      linarith [hγ.1, hj.2, show fssAngle Φ 0 (j * 1) = 0 by
        rw [fssAngle_def, hsub, InnerProductGeometry.subspaceAngle_bot]]
    simp [anglePrefixFreq_def, anglePrefixCount_def, hempty]
  exact hρ.ne' (tendsto_nhds_unique htend (by simp_rw [hzero]; exact tendsto_const_nhds))

private lemma fssSpanExcept_finrank_and_notMem {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    (i : Fin s) (m : ℕ+) :
    Module.finrank ℝ (fssSpanExcept Φ i m) = s - 1 ∧ Φ i m ∉ fssSpanExcept Φ i m := by
  have hli : LinearIndependent ℝ (fun j : Fin s ↦ Φ j m) :=
    (Dynamics.isFSS_iff_linearIndependent_at hA.1 hΦ.1 m).mp hΦ
  have hli_sub : LinearIndependent ℝ (fun j : { j : Fin s // j ≠ i } ↦ Φ j.1 m) :=
    hli.comp Subtype.val Subtype.val_injective
  have hdim : Module.finrank ℝ (fssSpanExcept Φ i m) = s - 1 := by
    rw [fssSpanExcept_def, finrank_span_eq_card hli_sub, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin]
  refine ⟨hdim, fun hmem ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  let d : Fin s → ℝ := fun k ↦ if hk : k = i then -1 else c ⟨k, hk⟩
  have hsum : ∑ k : Fin s, d k • Φ k m = 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ d k • Φ k m) (Finset.mem_univ i)]
    have herase : ∑ k ∈ Finset.univ.erase i, d k • Φ k m =
        ∑ j : { j : Fin s // j ≠ i }, c j • Φ j.1 m :=
      Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun k hk ↦ by simp [d, (Finset.mem_erase.mp hk).1])
    rw [herase, hc]; simp [d]
  have hdi := Fintype.linearIndependent_iff.mp hli d hsum i; simp [d] at hdi

private noncomputable def obliqueProjMatrix {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    (n : ℕ+) (i : Fin s) : Matrix (Fin s) (Fin s) ℝ :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin s) (n := Fin s)).symm
    (((hΦ.basisAt hA.1 n).coord i).smulRight (hΦ.basisAt hA.1 n i))

private lemma toEuclideanLin_obliqueProjMatrix {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    (n : ℕ+) (i : Fin s) (x : EuclideanSpace ℝ (Fin s)) :
    Matrix.toEuclideanLin (obliqueProjMatrix hA hΦ n i) x =
      ((hΦ.basisAt hA.1 n).coord i x) • Φ i n := by
  rw [obliqueProjMatrix, LinearEquiv.apply_symm_apply]
  simp

private lemma toEuclideanLin_obliqueProjMatrix_self {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    (n : ℕ+) (i : Fin s) :
    Matrix.toEuclideanLin (obliqueProjMatrix hA hΦ n i) (Φ i n) = Φ i n := by
  rw [toEuclideanLin_obliqueProjMatrix, ← Dynamics.IsFSS.basisAt_apply hA.1 hΦ n i,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]

private lemma toEuclideanLin_obliqueProjMatrix_of_ne {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    (n : ℕ+) {i j : Fin s} (hji : j ≠ i) :
    Matrix.toEuclideanLin (obliqueProjMatrix hA hΦ n i) (Φ j n) = 0 := by
  rw [toEuclideanLin_obliqueProjMatrix, ← Dynamics.IsFSS.basisAt_apply hA.1 hΦ n j,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hji.symm, zero_smul]

private lemma toEuclideanLin_obliqueProjMatrix_eq_zero_of_mem {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    (n : ℕ+) (i : Fin s) {x : EuclideanSpace ℝ (Fin s)} (hx : x ∈ fssSpanExcept Φ i n) :
    Matrix.toEuclideanLin (obliqueProjMatrix hA hΦ n i) x = 0 := by
  rw [fssSpanExcept_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨⟨j, hj⟩, rfl⟩ := hy
    exact toEuclideanLin_obliqueProjMatrix_of_ne hA hΦ n hj
  | zero => exact map_zero _
  | add _ _ _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul _ _ _ hu => rw [map_smul, hu, smul_zero]

private lemma sum_obliqueProjMatrix {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ) (n : ℕ+) :
    ∑ i : Fin s, obliqueProjMatrix hA hΦ n i = 1 := by
  apply (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin s) (n := Fin s)).injective
  rw [map_sum]
  ext x k
  have hsum : (∑ i : Fin s, Matrix.toEuclideanLin (obliqueProjMatrix hA hΦ n i) x) = x := by
    simp_rw [toEuclideanLin_obliqueProjMatrix, ← Dynamics.IsFSS.basisAt_apply hA.1 hΦ n,
      Module.Basis.coord_apply]
    exact (hΦ.basisAt hA.1 n).sum_repr x
  have hsum_k := congrArg (fun v : EuclideanSpace ℝ (Fin s) ↦ v.ofLp k) hsum
  simpa [Matrix.toEuclideanLin] using hsum_k

private lemma norm_obliqueProjMatrix_le {s : ℕ} [NeZero s] (hs1 : s ≠ 1)
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    (n : ℕ+) (i : Fin s) {γ : ℝ} (hγ_pos : 0 < γ) (hγ_pi : γ ≤ Real.pi / 2)
    (hγ_le : γ ≤ fssAngle Φ i n) :
    ‖obliqueProjMatrix hA hΦ n i‖ ≤ (Real.sin γ)⁻¹ := by
  obtain ⟨hdim, hp⟩ := fssSpanExcept_finrank_and_notMem hA hΦ i n
  have hs2 : 2 ≤ s := by have := NeZero.pos s; omega
  have hV : fssSpanExcept Φ i n ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hnorm := Matrix.norm_obliqueProj_eq_inv_sin_subspaceAngle (fssSpanExcept Φ i n) hV hdim hp
    (toEuclideanLin_obliqueProjMatrix_self hA hΦ n i)
    (fun x hx ↦ toEuclideanLin_obliqueProjMatrix_eq_zero_of_mem hA hΦ n i hx)
  rw [hnorm]
  have hpi : fssAngle Φ i n ≤ Real.pi / 2 :=
    InnerProductGeometry.subspaceAngle_le_pi_div_two hV
  have hnn : 0 ≤ InnerProductGeometry.subspaceAngle (Φ i n) (fssSpanExcept Φ i n) :=
    InnerProductGeometry.subspaceAngle_nonneg _ _
  have hsin_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ_pos (by linarith)
  exact inv_anti₀ hsin_pos (Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_pos], hγ_pi⟩ ⟨by linarith [Real.pi_pos], hpi⟩ hγ_le)

private lemma lyapExp_solOfInit_multPert {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    {R : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hR : Dynamics.IsAdmissibleMultPert R)
    (γ η : ℝ) (μ : Fin s → ℝ)
    (hR_eq : ∀ n : ℕ+, R n = ∑ i : Fin s,
      by classical exact Real.exp (η + if n ∈ angleSet Φ i γ 1 then μ i else 0) •
        obliqueProjMatrix hA hΦ n i)
    (i : Fin s) :
    Dynamics.lyapExp (Dynamics.solOfInit (fun n ↦ A n * R n) 1 (Φ i 1)) =
      Dynamics.limsupEnvelope (fun k ↦ expAvg Φ i k 1)
        (fun k ↦ anglePrefixFreq Φ i γ k 1) (μ i) + η := by
  classical
  let s_fn : ℕ+ → ℝ := fun n ↦ η + if n ∈ angleSet Φ i γ 1 then μ i else 0
  have hR_apply : ∀ n : ℕ+, Matrix.toEuclideanLin (R n) (Φ i n) = Real.exp (s_fn n) • Φ i n := by
    intro n
    rw [hR_eq n, map_sum]
    simp_rw [map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [toEuclideanLin_obliqueProjMatrix_of_ne hA hΦ n hji.symm, smul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
      toEuclideanLin_obliqueProjMatrix_self]
  let A' : ℕ+ → Matrix (Fin s) (Fin s) ℝ := fun n ↦ A n * R n
  have hA'_unit : ∀ n : ℕ+, IsUnit (A' n) := fun n ↦ (hA.1 n).mul (hR.1 n)
  have hsol_eq : ∀ n : ℕ+,
      Dynamics.solOfInit A' 1 (Φ i 1) n =
        Real.exp (∑ j ∈ Finset.Ico (1 : ℕ+) n, s_fn j) • Φ i n := by
    intro n
    refine PNat.recOn n ?_ fun m ih ↦ ?_
    · simp [Dynamics.solOfInit_self]
    · rw [Dynamics.isLinearDiscreteSol_solOfInit hA'_unit 1 (Φ i 1) m, ih]
      have hcomp : Matrix.toEuclideanLin (A m * R m)
          (Real.exp (∑ j ∈ Finset.Ico (1 : ℕ+) m, s_fn j) • Φ i m) =
          Real.exp (∑ j ∈ Finset.Ico (1 : ℕ+) m, s_fn j) •
            Matrix.toEuclideanLin (A m) (Matrix.toEuclideanLin (R m) (Φ i m)) := by
        rw [map_smul]; congr 1
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      rw [hcomp, hR_apply m, map_smul, ← hΦ.1 i m, smul_smul, ← Real.exp_add]
      congr 1; congr 1
      have hIco : Finset.Ico (1 : ℕ+) (m + 1) = insert m (Finset.Ico (1 : ℕ+) m) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]
        constructor
        · rintro ⟨h1x, hxm⟩
          rcases eq_or_lt_of_le (show x ≤ m from by
            change (x : ℕ) ≤ (m : ℕ); change (x : ℕ) < (m : ℕ) + 1 at hxm; omega) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨h1x, hlt⟩
        · rintro (rfl | ⟨h1x, hxm⟩)
          · exact ⟨x.pos, by change (x : ℕ) < (x : ℕ) + 1; omega⟩
          · exact ⟨h1x, hxm.trans (by change (m : ℕ) < (m : ℕ) + 1; omega)⟩
      rw [hIco, Finset.sum_insert (by simp), add_comm]
  let a : ℕ+ → ℝ := fun k ↦ expAvg Φ i k 1
  let b : ℕ+ → ℝ := fun k ↦ anglePrefixFreq Φ i γ k 1
  let g : ℕ+ → ℝ := fun j ↦ if j ∈ angleSet Φ i γ 1 then μ i else 0
  have hpt : ∀ n : ℕ+,
      Real.log ‖Dynamics.solOfInit A' 1 (Φ i 1) n‖ / (n : ℝ) =
        (a n + μ i * b n + η) + (-(η + g n)) / (n : ℝ) := by
    intro n
    have hΦ_ne : Φ i n ≠ 0 := by
      rw [← Dynamics.IsFSS.basisAt_apply hA.1 hΦ n i]
      exact (hΦ.basisAt hA.1 n).ne_zero i
    have hΦ_pos : 0 < ‖Φ i n‖ := norm_pos_iff.mpr hΦ_ne
    have hnorm : ‖Dynamics.solOfInit A' 1 (Φ i 1) n‖ =
        Real.exp (∑ j ∈ Finset.Ico (1 : ℕ+) n, s_fn j) * ‖Φ i n‖ := by
      rw [hsol_eq n, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hlog : Real.log ‖Dynamics.solOfInit A' 1 (Φ i 1) n‖ =
        (∑ j ∈ Finset.Ico (1 : ℕ+) n, s_fn j) + Real.log ‖Φ i n‖ := by
      rw [hnorm, Real.log_mul (Real.exp_pos _).ne' hΦ_pos.ne', Real.log_exp]
    have hsum_s : ∑ j ∈ Finset.Ico (1 : ℕ+) n, s_fn j =
        (n : ℝ) * η - η + (∑ j ∈ Finset.Ico (1 : ℕ+) n, g j) := by
      simp_rw [s_fn, Finset.sum_add_distrib, Finset.sum_const, card_Ico_one_pnat, nsmul_eq_mul]
      have hcast : (((n : ℕ) - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub n.pos, Nat.cast_one]
      rw [hcast]
      ring
    have hIcc : Finset.Icc (1 : ℕ+) n = insert n (Finset.Ico (1 : ℕ+) n) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨h1x, hxn⟩
        rcases eq_or_lt_of_le hxn with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨h1x, hlt⟩
      · rintro (rfl | ⟨h1x, hxn⟩)
        · exact ⟨x.pos, le_rfl⟩
        · exact ⟨h1x, hxn.le⟩
    have hsum_Icc : ∑ j ∈ Finset.Icc (1 : ℕ+) n, g j = (anglePrefixCount Φ i γ n 1 : ℝ) * μ i := by
      dsimp only [g]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Icc (1 : ℕ+) n).filter (fun j ↦ j ∈ angleSet Φ i γ 1) =
          anglePrefixFinset Φ i γ n 1 := by
        ext j; simp [mem_anglePrefixFinset_iff, Finset.mem_Icc]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, ← anglePrefixCount_def]
    have hsum_g : ∑ j ∈ Finset.Ico (1 : ℕ+) n, g j =
        (anglePrefixCount Φ i γ n 1 : ℝ) * μ i - g n := by
      have hsplit := Finset.sum_insert (f := g) (a := n) (s := Finset.Ico (1 : ℕ+) n) (by simp)
      rw [← hIcc, hsum_Icc] at hsplit
      linarith
    have ha_eq : a n = Real.log ‖Φ i n‖ / (n : ℝ) := by
      simp [a, expAvg_def]
    have hb_eq : b n = (anglePrefixCount Φ i γ n 1 : ℝ) / (n : ℝ) :=
      anglePrefixFreq_def Φ i γ n 1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (PNat.ne_zero n)
    rw [hlog, hsum_s, hsum_g, ha_eq, hb_eq]
    field_simp
    ring
  have hlim_eq :
      Filter.limsup (fun n : ℕ+ ↦ Real.log ‖Dynamics.solOfInit A' 1 (Φ i 1) n‖ / (n : ℝ)) atTop =
        Filter.limsup (fun n : ℕ+ ↦ a n + μ i * b n + η) atTop := by
    refine limsup_eq_of_tendsto_abs_sub fun ε hε ↦ ?_
    filter_upwards [(tendsto_const_div_pnat_zero (|η| + |μ i|)).eventually
      (gt_mem_nhds hε)] with n hn
    rw [hpt n, add_sub_cancel_left]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (PNat.pos n)
    have hg_le : |g n| ≤ |μ i| := by
      dsimp [g]; split_ifs <;> simp
    have hnum : |-(η + g n)| ≤ |η| + |μ i| := by
      rw [abs_neg]; exact (abs_add_le η (g n)).trans (add_le_add le_rfl hg_le)
    rw [abs_div, abs_of_pos hn_pos]
    exact (div_le_div_of_nonneg_right hnum hn_pos.le).trans hn.le
  obtain ⟨M₁, hM₁⟩ := Dynamics.bddAbove_expAvg_of_isLinearDiscreteSol hA (hΦ.1 i)
  obtain ⟨M₀, hM₀⟩ := Dynamics.bddBelow_expAvg_of_isLinearDiscreteSol hA (hΦ.1 i) (hΦ.2.ne_zero i)
  have h_le : atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ+ ↦ a n + μ i * b n) := by
    refine ⟨M₁ + |μ i|, eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
    have ha_le : a n ≤ M₁ := by
      simpa [a, expAvg_def] using hM₁ ⟨n, rfl⟩
    have hb_abs : |b n| ≤ 1 := by
      rw [abs_of_nonneg (anglePrefixFreq_bounds Φ i γ n 1).1]
      exact (anglePrefixFreq_bounds Φ i γ n 1).2
    have hb_le : μ i * b n ≤ |μ i| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hb_abs (abs_nonneg _)).trans_eq (mul_one _))
    linarith
  have h_ge : atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ+ ↦ a n + μ i * b n) := by
    refine ⟨M₀ - |μ i|, eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
    have ha_ge : M₀ ≤ a n := by
      simpa [a, expAvg_def] using hM₀ ⟨n, rfl⟩
    have hb_abs : |b n| ≤ 1 := by
      rw [abs_of_nonneg (anglePrefixFreq_bounds Φ i γ n 1).1]
      exact (anglePrefixFreq_bounds Φ i γ n 1).2
    have hb_ge : -|μ i| ≤ μ i * b n :=
      neg_le_of_abs_le (by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hb_abs (abs_nonneg _)).trans_eq (mul_one _))
    linarith
  rw [Dynamics.lyapExp_def, hlim_eq,
    limsup_add_const atTop (fun n : ℕ+ ↦ a n + μ i * b n) η h_le h_ge.isCoboundedUnder_le]
  rfl

end ProjectionsAndPerturbedTrajectories

section MainResults

/-- **Main perturbation theorem for splitted systems**: if a Lyapunov system admits a splitted
fundamental system of solutions `Φ`, then there exist constants `β > 0` and `δ > 0` such that
for any prescribed exponent shifts `ξ : Fin s → ℝ` with `ξ i ∈ [-δ, δ]`, there exists an
admissible multiplicative perturbation `R` satisfying
`‖R - 1‖_∞ ≤ β * max_i |ξ_i|` such that the perturbed solutions starting at `Φ i 1` have upper
Lyapunov exponents `χ(Φ i) + ξ i`. -/
theorem exists_multPert_lyapExp_eq_add {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    (hsp : IsSplittedFSS Φ) :
    ∃ β > 0, ∃ δ > 0, ∀ ξ : Fin s → ℝ, (∀ i, ξ i ∈ Set.Icc (-δ) δ) →
      ∃ R : ℕ+ → Matrix (Fin s) (Fin s) ℝ,
        Dynamics.IsAdmissibleMultPert R ∧
        Dynamics.seqSupNorm (fun n ↦ R n - 1) ≤
          β * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ i|) ∧
        ∀ i : Fin s,
          Dynamics.lyapExp (Dynamics.solOfInit (fun n ↦ A n * R n) 1 (Φ i 1)) =
            Dynamics.lyapExp (Φ i) + ξ i := by
  by_cases hs1 : s = 1
  · exact False.elim (not_isSplittedFSS_of_eq_one hs1 hA hΦ hsp)
  classical
  have hbr1 : ∀ i : Fin s, IsSigmaBrokenAway Φ i 1 := fun i ↦
    let ⟨_, hσ⟩ := (isSplittedFSS_iff_forall_brokenAway hA hΦ).mp hsp i
    isSigmaBrokenAway_of_isSigmaBrokenAway hA hΦ hσ 1
  choose γ_i hγ_i k_i hk_i hexp_i ρ'_i hρ'_i hfreq_i using hbr1
  set γ : ℝ := Finset.univ.inf' Finset.univ_nonempty γ_i
  have hγ_pos : 0 < γ := by
    obtain ⟨i_γ, _, hi_γ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty γ_i
    change 0 < Finset.univ.inf' Finset.univ_nonempty γ_i
    rw [hi_γ]; exact (hγ_i i_γ).1
  have hγ_pi : γ ≤ Real.pi / 2 := (Finset.inf'_le γ_i (Finset.mem_univ 0)).trans (hγ_i 0).2
  have hsin_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ_pos (by linarith)
  have hsin_le_one : Real.sin γ ≤ 1 := Real.sin_le_one γ
  have hsubseq : ∀ i : Fin s, ∃ k' : ℕ+ → ℕ+, StrictMono k' ∧
      Tendsto (fun j : ℕ+ ↦ expAvg Φ i (k' j) 1) atTop (𝓝 (Dynamics.lyapExp (Φ i))) ∧
      ∃ ρ_i : ℝ, 0 < ρ_i ∧ ρ_i ≤ 1 ∧
        Tendsto (fun j : ℕ+ ↦ anglePrefixFreq Φ i γ (k' j) 1) atTop (𝓝 ρ_i) := by
    intro i
    let u : ℕ+ → ℝ := fun j ↦ anglePrefixFreq Φ i γ (k_i i j) 1
    obtain ⟨φ, hφ_mono, hu_lim⟩ := exists_strictMono_tendsto_limsup_unit
      (u := u) (fun j ↦ anglePrefixFreq_bounds Φ i γ (k_i i j) 1)
    set ρ_i : ℝ := Filter.limsup u atTop
    have hu_le1 : atTop.IsBoundedUnder (· ≤ ·) u :=
      ⟨1, eventually_map.mpr (Eventually.of_forall fun j ↦ (anglePrefixFreq_bounds Φ i γ _ 1).2)⟩
    have hle_u : ∀ j : ℕ+, anglePrefixFreq Φ i (γ_i i) (k_i i j) 1 ≤ u j := fun j ↦
      anglePrefixFreq_mono_gamma Φ i (Finset.inf'_le γ_i (Finset.mem_univ i)) (k_i i j) 1
    have hρ_ge : ρ'_i i ≤ ρ_i :=
      (hfreq_i i).limsup_eq.symm.trans_le
        (limsup_le_limsup (Eventually.of_forall hle_u) (hfreq_i i).isCoboundedUnder_le hu_le1)
    have hu_cobdd : atTop.IsCoboundedUnder (· ≤ ·) (fun j : ℕ+ ↦ u (φ j)) :=
      ⟨0, fun _ hb ↦ let ⟨j, hj⟩ := (eventually_map.mp hb).exists
        (anglePrefixFreq_bounds Φ i γ (k_i i (φ j)) 1).1.trans hj⟩
    have hρ_le : ρ_i ≤ 1 := hu_lim.limsup_eq ▸
      limsup_le_of_le hu_cobdd (Eventually.of_forall fun j ↦ (anglePrefixFreq_bounds Φ i γ _ 1).2)
    exact ⟨k_i i ∘ φ, (hk_i i).comp hφ_mono,
      (hexp_i i).comp (strictMono_pnat_tendsto_atTop hφ_mono),
      ρ_i, (hρ'_i i).trans_le hρ_ge, hρ_le, hu_lim⟩
  choose k' hk' hexp' ρ_i hρ_pos hρ_le_one hfreq' using hsubseq
  set ρ : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ_i
  have hρ_pos_all : 0 < ρ := by
    obtain ⟨i_ρ, _, hi_ρ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ρ_i
    change 0 < Finset.univ.inf' Finset.univ_nonempty ρ_i
    rw [hi_ρ]; exact hρ_pos i_ρ
  have hρ_le_one_all : ρ ≤ 1 := (Finset.inf'_le ρ_i (Finset.mem_univ 0)).trans (hρ_le_one 0)
  set L₁ : ℝ := Real.sin γ / (4 * ((s : ℝ) + 1))
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hL₁_pos : 0 < L₁ := div_pos hsin_pos (by positivity)
  have hL₁_lt : L₁ < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨hδ₁_pos, _, hexp_δ₁, hexp_bound⟩ := exp_bounds_on_Icc hL₁_pos hL₁_lt
  set δ₁ : ℝ := Real.log (L₁ + 1) / 2
  set L : ℝ := L₁ / δ₁
  have hL_pos : 0 < L := div_pos hL₁_pos hδ₁_pos
  set δ : ℝ := δ₁ * ρ / 3
  set β : ℝ := (1 + 4 * (s : ℝ) / (ρ * Real.sin γ)) * L
  have hδ_pos : 0 < δ := by positivity
  have hβ_pos : 0 < β := by positivity
  refine ⟨β, hβ_pos, δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  set η : ℝ := Finset.univ.inf' Finset.univ_nonempty ξ
  set ζ : Fin s → ℝ := fun i ↦ ξ i - η
  set ε : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ i|)
  have hξ_abs : ∀ i : Fin s, |ξ i| ≤ δ := fun i ↦ abs_le.mpr (hξ i)
  obtain ⟨i_η, _, hi_η⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ξ
  have hη_abs_δ : |η| ≤ δ := by
    change |Finset.univ.inf' Finset.univ_nonempty ξ| ≤ δ
    rw [hi_η]; exact hξ_abs i_η
  have hη_abs_ε : |η| ≤ ε := by
    change |Finset.univ.inf' Finset.univ_nonempty ξ| ≤ ε
    rw [hi_η]; exact Finset.le_sup' (fun i ↦ |ξ i|) (Finset.mem_univ i_η)
  have hζ_nonneg : ∀ i : Fin s, 0 ≤ ζ i := fun i ↦
    sub_nonneg.mpr (Finset.inf'_le ξ (Finset.mem_univ i))
  have hζ_le_δ : ∀ i : Fin s, ζ i ≤ 2 * δ := fun i ↦ by
    have h1 : ξ i ≤ δ := (hξ i).2
    have h2 : -δ ≤ η := (abs_le.mp hη_abs_δ).1
    dsimp [ζ]; linarith
  have hζ_le_ε : ∀ i : Fin s, ζ i ≤ 2 * ε := fun i ↦ by
    have h1 : ξ i ≤ ε := (le_abs_self (ξ i)).trans
      (Finset.le_sup' (fun j ↦ |ξ j|) (Finset.mem_univ i))
    have h2 : -ε ≤ η := (abs_le.mp hη_abs_ε).1
    dsimp [ζ]; linarith
  have hμ_ex : ∀ i : Fin s, ∃ μ_i ∈ Set.Icc 0 (ζ i / ρ_i i),
      Dynamics.limsupEnvelope (fun k ↦ expAvg Φ i k 1)
        (fun k ↦ anglePrefixFreq Φ i γ k 1) μ_i = Dynamics.lyapExp (Φ i) + ζ i := by
    intro i
    let a_i : ℕ+ → ℝ := fun k ↦ expAvg Φ i k 1
    let b_i : ℕ+ → ℝ := fun k ↦ anglePrefixFreq Φ i γ k 1
    obtain ⟨M₁, hM₁⟩ := Dynamics.bddAbove_expAvg_of_isLinearDiscreteSol hA (hΦ.1 i)
    obtain ⟨M₀, hM₀⟩ := Dynamics.bddBelow_expAvg_of_isLinearDiscreteSol hA (hΦ.1 i) (hΦ.2.ne_zero i)
    have ha_bdd : Bornology.IsBounded (Set.range a_i) :=
      isBounded_iff_bddBelow_bddAbove.mpr
        ⟨⟨M₀, by rintro _ ⟨k, rfl⟩; simpa [a_i, expAvg_def] using hM₀ ⟨k, rfl⟩⟩,
         ⟨M₁, by rintro _ ⟨k, rfl⟩; simpa [a_i, expAvg_def] using hM₁ ⟨k, rfl⟩⟩⟩
    have hb_bdd : Bornology.IsBounded (Set.range b_i) :=
      isBounded_iff_bddBelow_bddAbove.mpr
        ⟨⟨0, by rintro _ ⟨k, rfl⟩; exact (anglePrefixFreq_bounds Φ i γ k 1).1⟩,
         ⟨1, by rintro _ ⟨k, rfl⟩; exact (anglePrefixFreq_bounds Φ i γ k 1).2⟩⟩
    have h0_eq : Dynamics.limsupEnvelope a_i b_i 0 = Dynamics.lyapExp (Φ i) := by
      rw [Dynamics.limsupEnvelope_zero, Dynamics.lyapExp_def]
      congr 1; ext k; simp [a_i, expAvg_def]
    have hexp_env : Tendsto (fun j ↦ a_i (k' i j)) atTop (𝓝 (Dynamics.limsupEnvelope a_i b_i 0)) :=
      h0_eq ▸ hexp' i
    have hres := Dynamics.exists_limsupEnvelope_eq ha_bdd hb_bdd
      (strictMono_pnat_tendsto_atTop (hk' i)) hexp_env (hfreq' i) (hρ_pos i) (hζ_nonneg i)
    rwa [h0_eq] at hres
  choose μ hμ_mem hμ_eq using hμ_ex
  have hμ_bound : ∀ i : Fin s, 0 ≤ μ i ∧ μ i ≤ ζ i / ρ := fun i ↦
    ⟨(hμ_mem i).1, (hμ_mem i).2.trans
      (div_le_div_of_nonneg_left (hζ_nonneg i) hρ_pos_all
        (Finset.inf'_le ρ_i (Finset.mem_univ i)))⟩
  let s_fn : Fin s → ℕ+ → ℝ := fun i n ↦ η + if n ∈ angleSet Φ i γ 1 then μ i else 0
  have hs_Icc : ∀ i n, s_fn i n ∈ Set.Icc (-δ₁) δ₁ := fun i n ↦ by
    rw [Set.mem_Icc, ← abs_le]
    have h1 : |s_fn i n| ≤ |η| + μ i := by
      dsimp [s_fn]
      refine (abs_add_le η _).trans (add_le_add le_rfl ?_)
      split_ifs
      · exact (abs_of_nonneg (hμ_bound i).1).le
      · simp [(hμ_bound i).1]
    have h2 : |η| + μ i ≤ δ + 2 * δ / ρ :=
      add_le_add hη_abs_δ ((hμ_bound i).2.trans (div_le_div_of_nonneg_right (hζ_le_δ i)
        hρ_pos_all.le))
    have h3 : δ ≤ δ / ρ := le_div_self hδ_pos.le hρ_pos_all hρ_le_one_all
    have h4 : δ + 2 * δ / ρ ≤ δ₁ := by
      have hdiv : δ / ρ + 2 * δ / ρ = δ₁ := by
        dsimp [δ]; field_simp; ring
      linarith
    exact h1.trans (h2.trans h4)
  let R : ℕ+ → Matrix (Fin s) (Fin s) ℝ := fun n ↦
    ∑ i : Fin s, Real.exp (s_fn i n) • obliqueProjMatrix hA hΦ n i
  have hR_sub : ∀ n : ℕ+, R n - 1 = (Real.exp η - 1) • (1 : Matrix (Fin s) (Fin s) ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ n ∈ angleSet Φ i γ 1),
        (Real.exp (η + μ i) - Real.exp η) • obliqueProjMatrix hA hΦ n i := by
    intro n
    have hsum1 : (1 : Matrix (Fin s) (Fin s) ℝ) = ∑ i : Fin s, obliqueProjMatrix hA hΦ n i :=
      (sum_obliqueProjMatrix hA hΦ n).symm
    have hsplit : R n - 1 = ∑ i : Fin s,
        (Real.exp (s_fn i n) - Real.exp η + (Real.exp η - 1)) • obliqueProjMatrix hA hΦ n i := by
      conv_lhs => rw [hsum1]
      dsimp [R]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc Real.exp (s_fn i n) • obliqueProjMatrix hA hΦ n i - obliqueProjMatrix hA hΦ n i
          = (Real.exp (s_fn i n) - 1) • obliqueProjMatrix hA hΦ n i := by
              rw [sub_smul, one_smul]
        _ = (Real.exp (s_fn i n) - Real.exp η + (Real.exp η - 1)) •
              obliqueProjMatrix hA hΦ n i := by
              congr 1; ring
    rw [hsplit]
    simp_rw [add_smul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [← Finset.smul_sum, sum_obliqueProjMatrix]
    · have hite : ∀ i : Fin s, (Real.exp (s_fn i n) - Real.exp η) • obliqueProjMatrix hA hΦ n i =
          if n ∈ angleSet Φ i γ 1 then
            (Real.exp (η + μ i) - Real.exp η) • obliqueProjMatrix hA hΦ n i else 0 := fun i ↦ by
        dsimp [s_fn]; split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
  have hP_norm : ∀ (n : ℕ+) (i : Fin s), n ∈ angleSet Φ i γ 1 →
      ‖obliqueProjMatrix hA hΦ n i‖ ≤ (Real.sin γ)⁻¹ := by
    intro n i hi
    rw [mem_angleSet_iff, mul_one] at hi
    exact norm_obliqueProjMatrix_le hs1 hA hΦ n i hγ_pos hγ_pi hi
  have hR_34 : ∀ n : ℕ+, ‖R n - 1‖ ≤ 3 / 4 := by
    intro n
    rw [hR_sub n]
    have hη_Icc : η ∈ Set.Icc (-δ₁) δ₁ :=
      abs_le.mp (hη_abs_δ.trans (by
        have h3 : δ ≤ δ / ρ := le_div_self hδ_pos.le hρ_pos_all hρ_le_one_all
        have h4 : δ / ρ ≤ 3 * δ / ρ := by
          gcongr; linarith
        have h5 : 3 * δ / ρ = δ₁ := by dsimp [δ]; field_simp
        linarith))
    have hterm1 : ‖(Real.exp η - 1) • (1 : Matrix (Fin s) (Fin s) ℝ)‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hone : ‖(1 : Matrix (Fin s) (Fin s) ℝ)‖ ≤ 1 := by
        rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
        simp
      have h1 : |Real.exp η - 1| ≤ L₁ := (hexp_bound η hη_Icc).1
      have h2 : L₁ ≤ 1 / 4 := by
        dsimp [L₁]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact (mul_le_of_le_one_right (abs_nonneg _) hone).trans (h1.trans h2)
    have hterm2 : ‖∑ i ∈ Finset.univ.filter (fun i ↦ n ∈ angleSet Φ i γ 1),
        (Real.exp (η + μ i) - Real.exp η) • obliqueProjMatrix hA hΦ n i‖ ≤ 1 / 2 := by
      refine (norm_sum_le _ _).trans ?_
      have hle_each : ∀ i ∈ Finset.univ.filter (fun i ↦ n ∈ angleSet Φ i γ 1),
          ‖(Real.exp (η + μ i) - Real.exp η) • obliqueProjMatrix hA hΦ n i‖ ≤
            2 * L₁ * (Real.sin γ)⁻¹ := by
        intro i hi
        have hmem : n ∈ angleSet Φ i γ 1 := (Finset.mem_filter.mp hi).2
        have hs_eq : s_fn i n = η + μ i := by dsimp [s_fn]; split_ifs; rfl
        have hdiff : |Real.exp (η + μ i) - Real.exp η| ≤ 2 * L₁ := by
          have hsub : Real.exp (η + μ i) - Real.exp η =
              (Real.exp (s_fn i n) - 1) - (Real.exp η - 1) := by rw [hs_eq]; ring
          rw [hsub]
          exact (abs_sub (Real.exp (s_fn i n) - 1) (Real.exp η - 1)).trans
            (add_le_add (hexp_bound (s_fn i n) (hs_Icc i n)).1 (hexp_bound η hη_Icc).1 |>.trans_eq
              (two_mul L₁).symm)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hdiff (hP_norm n i hmem) (norm_nonneg _) (by positivity)
      refine (Finset.sum_le_sum hle_each).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter (fun i ↦ n ∈ angleSet Φ i γ 1)).card : ℝ) ≤ (s : ℝ) := by
        exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin s)
      have hprod : (s : ℝ) * (2 * L₁ * (Real.sin γ)⁻¹) ≤ 1 / 2 := by
        have heq : (s : ℝ) * (2 * L₁ * (Real.sin γ)⁻¹) = (s : ℝ) / (2 * ((s : ℝ) + 1)) := by
          dsimp [L₁]
          have hsin_ne : Real.sin γ ≠ 0 := hsin_pos.ne'
          field_simp
          ring
        rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans hprod
    linarith [norm_add_le ((Real.exp η - 1) • (1 : Matrix (Fin s) (Fin s) ℝ))
      (∑ i ∈ Finset.univ.filter (fun i ↦ n ∈ angleSet Φ i γ 1),
        (Real.exp (η + μ i) - Real.exp η) • obliqueProjMatrix hA hΦ n i)]
  have hR_adm : Dynamics.IsAdmissibleMultPert R :=
    Dynamics.isAdmissibleMultPert_of_norm_sub_one_le (r := 3 / 4) (by norm_num) hR_34
  have hε_nonneg : 0 ≤ ε :=
    (abs_nonneg (ξ 0)).trans (Finset.le_sup' (fun i ↦ |ξ i|) (Finset.mem_univ 0))
  have hR_norm_le : ∀ n : ℕ+, ‖R n - 1‖ ≤ β * ε := by
    intro n
    rw [hR_sub n]
    have hη_Icc : η ∈ Set.Icc (-δ₁) δ₁ :=
      abs_le.mp (hη_abs_δ.trans (by
        have h3 : δ ≤ δ / ρ := le_div_self hδ_pos.le hρ_pos_all hρ_le_one_all
        have h4 : δ / ρ ≤ 3 * δ / ρ := by gcongr; linarith
        have h5 : 3 * δ / ρ = δ₁ := by dsimp [δ]; field_simp
        linarith))
    have hterm1 : ‖(Real.exp η - 1) • (1 : Matrix (Fin s) (Fin s) ℝ)‖ ≤ L * ε := by
      rw [norm_smul, Real.norm_eq_abs]
      have hone : ‖(1 : Matrix (Fin s) (Fin s) ℝ)‖ ≤ 1 := by
        rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
      exact (mul_le_of_le_one_right (abs_nonneg _) hone).trans
        ((hexp_bound η hη_Icc).2.trans (mul_le_mul_of_nonneg_left hη_abs_ε hL_pos.le))
    have hterm2 : ‖∑ i ∈ Finset.univ.filter (fun i ↦ n ∈ angleSet Φ i γ 1),
        (Real.exp (η + μ i) - Real.exp η) • obliqueProjMatrix hA hΦ n i‖ ≤
        (4 * (s : ℝ) / (ρ * Real.sin γ)) * L * ε := by
      refine (norm_sum_le _ _).trans ?_
      have hle_each : ∀ i ∈ Finset.univ.filter (fun i ↦ n ∈ angleSet Φ i γ 1),
          ‖(Real.exp (η + μ i) - Real.exp η) • obliqueProjMatrix hA hΦ n i‖ ≤
            (4 * L / ρ) * ε * (Real.sin γ)⁻¹ := by
        intro i hi
        have hmem : n ∈ angleSet Φ i γ 1 := (Finset.mem_filter.mp hi).2
        have hμ_Icc : μ i ∈ Set.Icc (-δ₁) δ₁ := by
          have h2 : 2 * δ / ρ ≤ δ₁ := by
            have hdiv : 2 * δ / ρ = (2 / 3) * δ₁ := by dsimp [δ]; field_simp
            linarith
          exact ⟨by linarith [(hμ_bound i).1], (hμ_bound i).2.trans
            ((div_le_div_of_nonneg_right (hζ_le_δ i) hρ_pos_all.le).trans h2)⟩
        have hexp_η_le : Real.exp η ≤ 2 :=
          (Real.exp_le_exp.mpr hη_Icc.2).trans hexp_δ₁
        have hdiff_eq : Real.exp (η + μ i) - Real.exp η = Real.exp η * (Real.exp (μ i) - 1) := by
          rw [Real.exp_add]; ring
        have hdiff : |Real.exp (η + μ i) - Real.exp η| ≤ (4 * L / ρ) * ε := by
          rw [hdiff_eq, abs_mul, abs_of_pos (Real.exp_pos η)]
          have hexp_μ : |Real.exp (μ i) - 1| ≤ L * (2 * ε / ρ) := by
            refine (hexp_bound (μ i) hμ_Icc).2.trans ?_
            rw [abs_of_nonneg (hμ_bound i).1]
            exact mul_le_mul_of_nonneg_left
              ((hμ_bound i).2.trans (div_le_div_of_nonneg_right (hζ_le_ε i) hρ_pos_all.le))
              hL_pos.le
          have hprod_le : Real.exp η * |Real.exp (μ i) - 1| ≤ 2 * (L * (2 * ε / ρ)) :=
            mul_le_mul hexp_η_le hexp_μ (abs_nonneg _) (by norm_num)
          exact hprod_le.trans_eq (by ring)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hdiff (hP_norm n i hmem) (norm_nonneg _) (by positivity)
      refine (Finset.sum_le_sum hle_each).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter (fun i ↦ n ∈ angleSet Φ i γ 1)).card : ℝ) ≤ (s : ℝ) := by
        exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin s)
      have hprod : (s : ℝ) * ((4 * L / ρ) * ε * (Real.sin γ)⁻¹) =
          (4 * (s : ℝ) / (ρ * Real.sin γ)) * L * ε := by
        ring
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq hprod
    have hsum_le : ‖(Real.exp η - 1) • (1 : Matrix (Fin s) (Fin s) ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ n ∈ angleSet Φ i γ 1),
          (Real.exp (η + μ i) - Real.exp η) • obliqueProjMatrix hA hΦ n i‖ ≤
        L * ε + (4 * (s : ℝ) / (ρ * Real.sin γ)) * L * ε :=
      (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hβ_eq : L * ε + (4 * (s : ℝ) / (ρ * Real.sin γ)) * L * ε = β * ε := by
      dsimp [β]; ring
    exact hsum_le.trans_eq hβ_eq
  have hsup_le : Dynamics.seqSupNorm (fun n ↦ R n - 1) ≤ β * ε :=
    (Dynamics.seqSupNorm_le_iff (Dynamics.bddAbove_norm_sub_one_of_isAdmissibleMultPert hR_adm)
      (β * ε)).mpr hR_norm_le
  refine ⟨R, hR_adm, hsup_le, fun i ↦ ?_⟩
  rw [lyapExp_solOfInit_multPert hA hΦ hR_adm γ η μ (fun _ ↦ rfl) i, hμ_eq i]
  dsimp [ζ]; ring

/-- **Spectral instability of non-normal splitted systems**: if a Lyapunov sequence `A` admits a
splitted fundamental system of solutions that is not normal, then the Lyapunov spectrum of `A`
is not stable. -/
theorem not_isLyapSpectrumStable_of_isSplittedFSS_not_normal {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    (hsp : IsSplittedFSS Φ) (hnot : ¬ Dynamics.IsNormalFSS A Φ) :
    ¬ Dynamics.IsLyapSpectrumStable A := by
  intro hst
  let σ : Equiv.Perm (Fin s) := Tuple.sort (fun i ↦ Dynamics.lyapExp (Φ i))
  let μ : Fin s → ℝ := (fun i ↦ Dynamics.lyapExp (Φ i)) ∘ σ
  have hμ_mono : Monotone μ := Tuple.monotone_sort (fun i ↦ Dynamics.lyapExp (Φ i))
  have hμ_ne : μ ≠ (Dynamics.lyapSpectrum A).1 := by
    intro heq
    obtain ⟨Ψ, hΨ_fss, hΨ_norm⟩ := Dynamics.exists_isNormalFSS hA
    have hspec_eq := Dynamics.lyapSpectrum_eq_sort_of_isNormalFSS hA hΨ_fss hΨ_norm
    apply hnot
    intro a
    have hperm₁ : (Finset.univ.filter fun i ↦ Dynamics.lyapExp (Φ i) ≤ a).card =
        (Finset.univ.filter fun i ↦ μ i ≤ a).card :=
      (Finset.card_equiv σ fun i ↦ by simp [μ]).symm
    have hperm₂ : (Finset.univ.filter fun i ↦
        ((fun k ↦ Dynamics.lyapExp (Ψ k)) ∘
          Tuple.sort (fun k ↦ Dynamics.lyapExp (Ψ k))) i ≤ a).card =
        (Finset.univ.filter fun i ↦ Dynamics.lyapExp (Ψ i) ≤ a).card :=
      Finset.card_equiv (Tuple.sort (fun k ↦ Dynamics.lyapExp (Ψ k))) fun i ↦ by simp
    rw [hperm₁, heq, hspec_eq, hperm₂, hΨ_norm a]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hμ_ne
  set α : ℝ := |μ i₀ - (Dynamics.lyapSpectrum A).1 i₀| / 2
  have hα_pos : 0 < α := half_pos (abs_pos.mpr (sub_ne_zero.mpr hi₀))
  obtain ⟨δ₀, hδ₀_pos, hsub⟩ := (Dynamics.isLyapSpectrumStable_iff_mult hA).mp hst α hα_pos
  obtain ⟨β, hβ_pos, δ, hδ_pos, hpert⟩ := exists_multPert_lyapExp_eq_add hA hΦ hsp
  set ε : ℝ := min (α / 2) (min δ (δ₀ / (2 * β)))
  have hε_pos : 0 < ε := lt_min (half_pos hα_pos) (lt_min hδ_pos (div_pos hδ₀_pos (by positivity)))
  have hε_α : ε ≤ α / 2 := min_le_left _ _
  have hε_δ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_δ₀ : ε ≤ δ₀ / (2 * β) := (min_le_right _ _).trans (min_le_right _ _)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  let μ' : Fin s → ℝ := fun k ↦ μ k + (ε / (2 * (s : ℝ))) * (k : ℝ)
  have hμ'_strict : StrictMono μ' := fun j k hjk ↦ by
    have h1 : μ j ≤ μ k := hμ_mono hjk.le
    have h2 : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
    have h3 : 0 < ε / (2 * (s : ℝ)) := div_pos hε_pos (by positivity)
    dsimp [μ']; nlinarith
  have hμ'_diff : ∀ k : Fin s, |μ' k - μ k| < ε := fun k ↦ by
    have hnonneg : 0 ≤ (ε / (2 * (s : ℝ))) * (k : ℝ) := by positivity
    have hlt : (ε / (2 * (s : ℝ))) * (k : ℝ) < ε := by
      have hk_lt : (k : ℝ) < (s : ℝ) := Nat.cast_lt.mpr k.isLt
      have h1 : (ε / (2 * (s : ℝ))) * (k : ℝ) ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have heq : μ' k - μ k = (ε / (2 * (s : ℝ))) * (k : ℝ) := by dsimp [μ']; ring
    rw [heq, abs_of_nonneg hnonneg]; exact hlt
  let ξ : Fin s → ℝ := fun i ↦ μ' (σ.symm i) - μ (σ.symm i)
  have hξ_Icc : ∀ i : Fin s, ξ i ∈ Set.Icc (-δ) δ := fun i ↦
    abs_le.mp ((hμ'_diff (σ.symm i)).le.trans hε_δ)
  obtain ⟨R, hR_adm, hR_sup, hR_exp⟩ := hpert ξ hξ_Icc
  have hsup_lt : Dynamics.seqSupNorm (fun n ↦ R n - 1) < δ₀ := by
    have hmax_le : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ i|) ≤ ε :=
      Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hμ'_diff (σ.symm i)).le
    have hβ_le : β * ε ≤ δ₀ / 2 := by
      rw [← le_div_iff₀' hβ_pos]
      exact hε_δ₀.trans_eq (by ring)
    linarith [mul_le_mul_of_nonneg_left hmax_le hβ_pos.le]
  let A' : ℕ+ → Matrix (Fin s) (Fin s) ℝ := fun n ↦ A n * R n
  have hA' : Dynamics.IsLyapunovSeq A' := isLyapunovSeq_mul hA hR_adm
  let Ψ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s) := fun k ↦ Dynamics.solOfInit A' 1 (Φ (σ k) 1)
  have hΨ_sol : ∀ k : Fin s, Dynamics.IsLinearDiscreteSol A' (Ψ k) := fun k ↦
    Dynamics.isLinearDiscreteSol_solOfInit hA'.1 1 (Φ (σ k) 1)
  have hΨ_fss : Dynamics.IsFSS A' Ψ := by
    rw [Dynamics.isFSS_iff_linearIndependent_at hA'.1 hΨ_sol 1]
    have hli₁ : LinearIndependent ℝ (fun i : Fin s ↦ Φ i 1) :=
      (Dynamics.isFSS_iff_linearIndependent_at hA.1 hΦ.1 1).mp hΦ
    have hli₂ : LinearIndependent ℝ (fun k : Fin s ↦ Φ (σ k) 1) := hli₁.comp σ σ.injective
    simpa [Ψ, Dynamics.solOfInit_self] using hli₂
  have hΨ_exp : ∀ k : Fin s, Dynamics.lyapExp (Ψ k) = μ' k := fun k ↦ by
    dsimp [Ψ, A']
    rw [hR_exp (σ k)]
    simp [μ, ξ]
  have hΨ_ne : Pairwise fun j k ↦ Dynamics.lyapExp (Ψ j) ≠ Dynamics.lyapExp (Ψ k) :=
    fun j k hjk ↦ by dsimp only; rw [hΨ_exp j, hΨ_exp k]; exact hμ'_strict.injective.ne hjk
  have hΨ_norm : Dynamics.IsNormalFSS A' Ψ :=
    Dynamics.isNormalFSS_of_pairwise_ne hA' hΨ_fss hΨ_ne
  have hspec_A' : (Dynamics.lyapSpectrum A').1 = μ' := by
    have hmono : Monotone fun k ↦ Dynamics.lyapExp (Ψ k) := by
      simpa [hΨ_exp] using hμ'_strict.monotone
    rw [Dynamics.lyapSpectrum_eq_of_isNormalFSS hA' hΨ_fss hΨ_norm hmono]
    exact funext hΨ_exp
  have hmem_ball : Dynamics.lyapSpectrum A' ∈ Dynamics.multSpectralBall A δ₀ :=
    ⟨R, ⟨hR_adm, hsup_lt⟩, rfl⟩
  have hmem_nbhd := (Dynamics.mem_specNbhd_iff (Dynamics.lyapSpectrum A).1 α
    (Dynamics.lyapSpectrum A')).mp (hsub hmem_ball) i₀
  rw [hspec_A'] at hmem_nbhd
  have htri : |μ i₀ - (Dynamics.lyapSpectrum A).1 i₀| ≤
      |μ i₀ - μ' i₀| + |μ' i₀ - (Dynamics.lyapSpectrum A).1 i₀| := abs_sub_le _ _ _
  rw [abs_sub_comm (μ i₀) (μ' i₀)] at htri
  have h2α : |μ i₀ - (Dynamics.lyapSpectrum A).1 i₀| = 2 * α := by dsimp [α]; ring
  linarith [hμ'_diff i₀]

/-- **Normality of splitted FSS under spectral stability**: if the Lyapunov spectrum of a
Lyapunov system `A` is stable, then every splitted fundamental system of solutions of `A` is
normal. -/
theorem isNormalFSS_of_isLyapSpectrumStable_of_isSplittedFSS {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    (hst : Dynamics.IsLyapSpectrumStable A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    (hsp : IsSplittedFSS Φ) : Dynamics.IsNormalFSS A Φ := by
  by_contra hnot
  exact not_isLyapSpectrumStable_of_isSplittedFSS_not_normal hA hΦ hsp hnot hst

/-- **Openness of simple splitted Lyapunov spectra**: if a Lyapunov system `A` is splitted and
has pairwise distinct Lyapunov exponents (`StrictMono (Dynamics.lyapSpectrum A).1`), then its
Lyapunov spectrum is open. -/
theorem isLyapSpectrumOpen_of_isSplitted_of_strictMono {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    (hsp : IsSplitted A) (hstrict : StrictMono (Dynamics.lyapSpectrum A).1) :
    Dynamics.IsLyapSpectrumOpen A := by
  obtain ⟨Φ, hΦ_fss, hΦ_norm, hΦ_sp⟩ := hsp
  let σ : Equiv.Perm (Fin s) := Tuple.sort (fun i ↦ Dynamics.lyapExp (Φ i))
  have hspec_eq : ∀ k : Fin s, (Dynamics.lyapSpectrum A).1 k = Dynamics.lyapExp (Φ (σ k)) :=
    fun k ↦ congrFun (Dynamics.lyapSpectrum_eq_sort_of_isNormalFSS hA hΦ_fss hΦ_norm) k
  obtain ⟨β, hβ_pos, δ, hδ_pos, hpert⟩ := exists_multPert_lyapExp_eq_add hA hΦ_fss hΦ_sp
  intro ε hε_pos
  have hex_γ : ∃ γ > 0, γ ≤ ε / β ∧ γ ≤ δ ∧
      (∀ i j : Fin s, i < j →
        2 * γ < (Dynamics.lyapSpectrum A).1 j - (Dynamics.lyapSpectrum A).1 i) := by
    by_cases hs1 : s = 1
    · refine ⟨min (ε / β) δ, lt_min (div_pos hε_pos hβ_pos) hδ_pos, min_le_left _ _,
        min_le_right _ _, fun i j hij ↦ ?_⟩
      exfalso
      have hij' : (i : ℕ) < (j : ℕ) := hij
      omega
    · have hs2 : 2 ≤ s := by have := NeZero.pos s; omega
      have hne1 : (Finset.univ : Finset (Fin (s - 1))).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      let gap : Fin (s - 1) → ℝ := fun i ↦
        (Dynamics.lyapSpectrum A).1 ⟨i.1 + 1, by omega⟩ -
          (Dynamics.lyapSpectrum A).1 ⟨i.1, by omega⟩
      have hgap_pos : ∀ i : Fin (s - 1), 0 < gap i := fun i ↦
        sub_pos.mpr (hstrict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)))
      set η : ℝ := (1 / 3) * (Finset.univ : Finset (Fin (s - 1))).inf' hne1 gap
      have hη_pos : 0 < η := by
        obtain ⟨i_g, _, hi_g⟩ := Finset.exists_mem_eq_inf' hne1 gap
        exact mul_pos (by norm_num) (hi_g ▸ hgap_pos i_g)
      refine ⟨min η (min (ε / β) δ), lt_min hη_pos (lt_min (div_pos hε_pos hβ_pos) hδ_pos),
        (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _), fun i j hij ↦ ?_⟩
      have hγ_le_η : min η (min (ε / β) δ) ≤ η := min_le_left _ _
      let i' : Fin (s - 1) := ⟨i.1, by have := j.isLt; have : (i : ℕ) < (j : ℕ) := hij; omega⟩
      have h3η : 3 * η ≤ (Dynamics.lyapSpectrum A).1 j - (Dynamics.lyapSpectrum A).1 i := by
        have hinf : 3 * η ≤ gap i' := by
          have hle := Finset.inf'_le gap (Finset.mem_univ i')
          dsimp [η]; linarith
        have hj_ge : (Dynamics.lyapSpectrum A).1 ⟨i'.1 + 1, by omega⟩ ≤
            (Dynamics.lyapSpectrum A).1 j :=
          hstrict.monotone (Fin.mk_le_mk.mpr (by change (i : ℕ) + 1 ≤ (j : ℕ); exact hij))
        have hi_eq : (⟨i'.1, by omega⟩ : Fin s) = i := Fin.ext rfl
        dsimp [gap] at hinf
        rw [hi_eq] at hinf
        linarith
      linarith
  obtain ⟨γ, hγ_pos, hγ_εβ, hγ_δ, hγ_gap⟩ := hex_γ
  refine ⟨γ, hγ_pos, fun μ hμ ↦ ?_⟩
  rw [Dynamics.mem_specNbhd_iff] at hμ
  let ξ : Fin s → ℝ := fun i ↦ μ.1 (σ.symm i) - (Dynamics.lyapSpectrum A).1 (σ.symm i)
  have hξ_lt_γ : ∀ i : Fin s, |ξ i| < γ := fun i ↦ hμ (σ.symm i)
  have hξ_Icc : ∀ i : Fin s, ξ i ∈ Set.Icc (-δ) δ := fun i ↦
    abs_le.mp ((hξ_lt_γ i).le.trans hγ_δ)
  obtain ⟨R, hR_adm, hR_sup, hR_exp⟩ := hpert ξ hξ_Icc
  have hsup_lt_ε : Dynamics.seqSupNorm (fun n ↦ R n - 1) < ε := by
    obtain ⟨i_m, _, hi_m⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |ξ i|)
    have hmax_lt : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ i|) < γ :=
      hi_m ▸ hξ_lt_γ i_m
    have hβ_lt : β * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ i|) < β * γ :=
      mul_lt_mul_of_pos_left hmax_lt hβ_pos
    have hβγ_le : β * γ ≤ ε := (mul_le_mul_of_nonneg_left hγ_εβ hβ_pos.le).trans_eq
      (mul_div_cancel₀ ε hβ_pos.ne')
    linarith
  let A' : ℕ+ → Matrix (Fin s) (Fin s) ℝ := fun n ↦ A n * R n
  have hA' : Dynamics.IsLyapunovSeq A' := isLyapunovSeq_mul hA hR_adm
  let Ψ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s) := fun k ↦ Dynamics.solOfInit A' 1 (Φ (σ k) 1)
  have hΨ_sol : ∀ k : Fin s, Dynamics.IsLinearDiscreteSol A' (Ψ k) := fun k ↦
    Dynamics.isLinearDiscreteSol_solOfInit hA'.1 1 (Φ (σ k) 1)
  have hΨ_fss : Dynamics.IsFSS A' Ψ := by
    rw [Dynamics.isFSS_iff_linearIndependent_at hA'.1 hΨ_sol 1]
    have hli₁ : LinearIndependent ℝ (fun i : Fin s ↦ Φ i 1) :=
      (Dynamics.isFSS_iff_linearIndependent_at hA.1 hΦ_fss.1 1).mp hΦ_fss
    have hli₂ : LinearIndependent ℝ (fun k : Fin s ↦ Φ (σ k) 1) := hli₁.comp σ σ.injective
    simpa [Ψ, Dynamics.solOfInit_self] using hli₂
  have hΨ_exp : ∀ k : Fin s, Dynamics.lyapExp (Ψ k) = μ.1 k := fun k ↦ by
    dsimp [Ψ, A']
    rw [hR_exp (σ k), ← hspec_eq k]
    simp [ξ]
  have hμ_strict : StrictMono μ.1 := fun i j hij ↦ by
    have hi := (abs_lt.mp (hμ i)).2
    have hj := (abs_lt.mp (hμ j)).1
    linarith [hγ_gap i j hij]
  have hΨ_ne : Pairwise fun j k ↦ Dynamics.lyapExp (Ψ j) ≠ Dynamics.lyapExp (Ψ k) :=
    fun j k hjk ↦ by dsimp only; rw [hΨ_exp j, hΨ_exp k]; exact hμ_strict.injective.ne hjk
  have hΨ_norm : Dynamics.IsNormalFSS A' Ψ :=
    Dynamics.isNormalFSS_of_pairwise_ne hA' hΨ_fss hΨ_ne
  have hspec_A' : Dynamics.lyapSpectrum A' = μ := by
    have hspec_fun : (Dynamics.lyapSpectrum A').1 = fun i ↦ Dynamics.lyapExp (Ψ i) :=
      Dynamics.lyapSpectrum_eq_of_isNormalFSS hA' hΨ_fss hΨ_norm (by simpa [hΨ_exp] using μ.2)
    ext k
    rw [congrFun hspec_fun k, hΨ_exp k]
  exact (Dynamics.mem_multSpectralBall_iff A ε μ).mpr ⟨R, ⟨hR_adm, hsup_lt_ε⟩, hspec_A'.symm⟩

/-- **Local assignability of simple splitted Lyapunov spectra**: if a Lyapunov system `A` is
splitted and has pairwise distinct Lyapunov exponents (`StrictMono (Dynamics.lyapSpectrum A).1`),
then its Lyapunov spectrum is locally assignable under small multiplicative matrix controls. -/
theorem isLyapSpectrumLocallyAssignable_of_isSplitted_of_strictMono {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    (hsp : IsSplitted A) (hstrict : StrictMono (Dynamics.lyapSpectrum A).1) :
    Dynamics.IsLyapSpectrumLocallyAssignable A :=
  (Dynamics.isLyapSpectrumOpen_iff_locallyAssignable A).mp
    (isLyapSpectrumOpen_of_isSplitted_of_strictMono hA hsp hstrict)

end MainResults

end Papers.arxiv_2106_14691
