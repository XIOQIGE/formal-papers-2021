module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# ODE Comparison, Ha–Ryoo Orthogonal Matrix Inequalities, and Integrable-Forcing Decay

Reusable analytic estimates supporting the invariant-region, aggregation, and locking arguments
for weakly coupled Lohe tensor and swarm-sphere / orthogonal-matrix systems in
Seung-Yeal Ha, Dohyun Kim, and Hansol Park, *An algebraic approach for the weak coupling of
multiple Lohe tensor models* (`arXiv:2112.14272v1`).

## Main declarations

- **Finite-family ODE barrier, exponential decay, and entrance lemmas**:
  - `Papers.arxiv_2112_14272.forall_lt_of_hasDerivAt_at_max`,
    `Papers.arxiv_2112_14272.forall_lt_of_hasDerivAt_at_max_Ici`:
    strict barrier preservation when attaining `B` forces a strictly negative derivative.
  - `Papers.arxiv_2112_14272.forall_gt_of_hasDerivAt_at_min`,
    `Papers.arxiv_2112_14272.forall_gt_of_hasDerivAt_at_min_Ici`:
    dual strict lower-barrier preservation.
  - `Papers.arxiv_2112_14272.forall_le_exp_of_hasDerivAt_at_max`,
    `Papers.arxiv_2112_14272.forall_ge_exp_of_hasDerivAt_at_min`:
    exponential comparison for extremal trajectories satisfying `f' ≤ -a f + b` (resp.
    `-a f + b ≤ f'`).
  - `Papers.arxiv_2112_14272.exists_forall_lt_of_hasDerivAt_at_max_neg`,
    `Papers.arxiv_2112_14272.exists_forall_gt_of_hasDerivAt_at_min_pos`:
    finite-time entrance and trapping lemmas under uniform negative (resp. positive) drift above a
    threshold.
- **Orthogonal matrix and skew-symmetric Frobenius estimates**:
  - `Papers.arxiv_2112_14272.frobenius_norm_mul_orthogonal_right`,
    `Papers.arxiv_2112_14272.frobenius_norm_orthogonal_left_mul`,
    `Papers.arxiv_2112_14272.frobenius_norm_sub_eq_one_sub_mul_transpose`:
    orthogonal invariance of the Frobenius norm.
  - `Papers.arxiv_2112_14272.frobenius_norm_one_sub_sq`:
    identity `‖1 - G‖² = 2 n - 2 \mathrm{tr}(G)` for orthogonal `G`.
  - `Papers.arxiv_2112_14272.trace_mul_nonneg_of_posSemidef`,
    `Papers.arxiv_2112_14272.trace_mul_le_trace_mul_trace_of_posSemidef`:
    trace positivity and submultiplicativity `0 ≤ \mathrm{tr}(P Q) ≤ \mathrm{tr}(P) \mathrm{tr}(Q)`
    for real positive-semidefinite matrices.
  - `Papers.arxiv_2112_14272.trace_sub_mul_sq_ge_haRyoo`,
    `Papers.arxiv_2112_14272.trace_sub_mul_sq_ge_haRyoo_right`:
    the Ha–Ryoo orthogonal-matrix trace lower bounds.
  - `Papers.arxiv_2112_14272.abs_trace_mul_le_frobenius`,
    `Papers.arxiv_2112_14272.abs_trace_mul_skew_le`:
    Cauchy–Schwarz and skew-symmetric trace bounds `|\mathrm{tr}(G A)| ≤ ‖1 - G‖ ‖A‖`.
  - `Papers.arxiv_2112_14272.norm_toEuclideanLin_le_frobenius_mul`,
    `Papers.arxiv_2112_14272.abs_inner_toEuclideanLin_le`,
    `Papers.arxiv_2112_14272.abs_inner_skew_le`:
    Frobenius bounds on Euclidean matrix actions and skew-symmetric pairings.
  - Note: Frobenius submultiplicativity `‖A * B‖ ≤ ‖A‖ * ‖B‖` is already provided by Mathlib as
    `Matrix.frobenius_norm_mul` (and `norm_mul_le` under `Matrix.Norms.Frobenius`).
- **Integrable-forcing asymptotic decay**:
  - `Papers.arxiv_2112_14272.tendsto_zero_of_hasDerivAt_le_neg_mul_add_integrable`:
    `y t → 0` as `t → ∞` from `y' ≤ -a y + f` with `a > 0`, `f ≥ 0`, and
    `IntegrableOn f (Ici 0) volume`.

## Source correspondence

- `main.tex` (`arXiv:2112.14272v1`):
  - Section 2: motivates the barrier and
    skew-symmetric matrix estimates for coupled sphere and matrix ensembles.
  - Section 5.6: unique factorizability context reducing coupled tensor flows to low-rank spheres
    and orthogonal/unitary factors.
  - Section 6: Lemma `\label{L6.1}` and Theorem `\label{T6.1}` (Section 6.1), Theorem
    `\label{T6.2}` (Section 6.2), and Lemma
    `\label{L6.2}`, the Cho–Ha–Huang–Jin–Ko Lemma A.1 (`\cite{C-H-H-J-K}`, lines 2389–2400), and
    Theorem `\label{T6.3}` (Section 6.3).

## Source discrepancy notes

- In `main.tex` line 2088 (proof of Lemma `\label{L6.1}`), the Ha–Ryoo lower bound for `g'_{ij}` is
  written with `=` rather than `≥`, and the second bracket repeats `‖I_n - G_{kj}‖²` instead of
  `‖I_n - G_{ki}‖²` (cf. line 2094); `trace_sub_mul_sq_ge_haRyoo` and
  `trace_sub_mul_sq_ge_haRyoo_right` state the exact matrix trace inequalities.
- In `main.tex` lines 2389–2400 (citing `\cite{C-H-H-J-K}` Lemma A.1), the informal statement
  assumes `f ∈ (L¹ ∩ L∞)(ℝ₊)` and `f(t) → 0` as `t → ∞`;
  `tendsto_zero_of_hasDerivAt_le_neg_mul_add_integrable` establishes `y t → 0` under only `f ≥ 0`
  and `IntegrableOn f (Ici 0) volume`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2112_14272

section ODEComparison

variable {ι : Type*}

/-- If a finite family of continuous functions on `[0, T]` starts strictly below `B`, and whenever
all members are at most `B` at `t ∈ (0, T]`, any member attaining `B` has strictly negative
derivative, then every member remains strictly below `B` on `[0, T]`. -/
theorem forall_lt_of_hasDerivAt_at_max [Finite ι] {f f' : ι → ℝ → ℝ} {T B : ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Icc 0 T))
    (hf_deriv : ∀ i, ∀ t ∈ Ioc 0 T, HasDerivAt (f i) (f' i t) t)
    (hf0 : ∀ i, f i 0 < B)
    (hmax : ∀ t ∈ Ioc 0 T, ∀ i, (∀ j, f j t ≤ B) → f i t = B → f' i t < 0) :
    ∀ t ∈ Icc 0 T, ∀ i, f i t < B := by
  have := Fintype.ofFinite ι
  by_cases hT : 0 < T
  · by_contra! hnot
    obtain ⟨t₁, ht₁, i₁, hi₁⟩ := hnot
    let S : Set ℝ := {t ∈ Icc 0 T | ∃ i, B ≤ f i t}
    have hS_ne : S.Nonempty := ⟨t₁, ht₁, i₁, hi₁⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hS_closed : IsClosed S := by
      have h_eq : S = ⋃ i : ι, (Icc 0 T ∩ f i ⁻¹' Ici B) := by
        ext t
        simp [S]
      rw [h_eq]
      exact isClosed_iUnion_of_finite fun i ↦
        (hf_cont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t₀ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_Icc : t₀ ∈ Icc 0 T := ht₀_mem.1
    obtain ⟨i₀, hi₀⟩ := ht₀_mem.2
    have ht₀_ne : t₀ ≠ 0 := by
      intro h0
      rw [h0] at hi₀
      exact absurd hi₀ (not_le_of_gt (hf0 i₀))
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 ht₀_ne.symm
    have h_before : ∀ t ∈ Ico 0 t₀, ∀ j, f j t < B := by
      intro t ht j
      by_contra! hj
      have ht_S : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₀_Icc.2⟩, j, hj⟩
      exact absurd (csInf_le hS_bdd ht_S) (not_le_of_gt ht.2)
    have h_le : ∀ j, f j t₀ ≤ B := by
      intro j
      have hsub : Ico 0 t₀ ⊆ Icc 0 T := fun _ ht ↦ ⟨ht.1, ht.2.le.trans ht₀_Icc.2⟩
      have htend : Tendsto (f j) (𝓝[<] t₀) (𝓝 (f j t₀)) :=
        (hf_cont j t₀ ht₀_Icc).mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT ht₀_pos) hsub))
      have hev : ∀ᶠ t in 𝓝[<] t₀, f j t ≤ B :=
        eventually_of_mem (Ico_mem_nhdsLT ht₀_pos) fun t ht ↦ (h_before t ht j).le
      exact le_of_tendsto htend hev
    have hi₀_eq : f i₀ t₀ = B := le_antisymm (h_le i₀) hi₀
    have hderiv_neg : f' i₀ t₀ < 0 := hmax t₀ ⟨ht₀_pos, ht₀_Icc.2⟩ i₀ h_le hi₀_eq
    have hslope : Tendsto (slope (f i₀) t₀) (𝓝[<] t₀) (𝓝 (f' i₀ t₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hf_deriv i₀ t₀ ⟨ht₀_pos, ht₀_Icc.2⟩)).mono_left
        (nhdsWithin_mono t₀ fun _ hx ↦ ne_of_lt hx)
    have h_neg_slope : ∀ᶠ t in 𝓝[<] t₀, slope (f i₀) t₀ t < 0 :=
      hslope.eventually (Iio_mem_nhds hderiv_neg)
    obtain ⟨t, ht_neg, ht_Ico⟩ := (h_neg_slope.and (Ico_mem_nhdsLT ht₀_pos)).exists
    have ht_lt : t < t₀ := ht_Ico.2
    have hmul : 0 < (t - t₀) * slope (f i₀) t₀ t :=
      mul_pos_of_neg_of_neg (sub_neg.mpr ht_lt) ht_neg
    rw [slope_def_field, mul_div_cancel₀ _ (sub_ne_zero.mpr ht_lt.ne), hi₀_eq] at hmul
    exact absurd (h_before t ht_Ico i₀) (not_lt_of_ge (by linarith))
  · intro t ht i
    have ht0 : t = 0 := le_antisymm (ht.2.trans (not_lt.mp hT)) ht.1
    simpa [ht0] using hf0 i

/-- Global `[0, ∞)` version of
`Papers.arxiv_2112_14272.forall_lt_of_hasDerivAt_at_max`. -/
theorem forall_lt_of_hasDerivAt_at_max_Ici [Finite ι] {f f' : ι → ℝ → ℝ} {B : ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ici 0))
    (hf_deriv : ∀ i, ∀ t > 0, HasDerivAt (f i) (f' i t) t)
    (hf0 : ∀ i, f i 0 < B)
    (hmax : ∀ t > 0, ∀ i, (∀ j, f j t ≤ B) → f i t = B → f' i t < 0) :
    ∀ t ≥ 0, ∀ i, f i t < B := by
  intro t ht i
  exact forall_lt_of_hasDerivAt_at_max (T := t)
    (fun j ↦ (hf_cont j).mono fun _ hs ↦ hs.1)
    (fun j s hs ↦ hf_deriv j s hs.1)
    hf0 (fun s hs ↦ hmax s hs.1) t ⟨ht, le_rfl⟩ i

/-- Dual strict lower-barrier preservation on `[0, T]`. -/
theorem forall_gt_of_hasDerivAt_at_min [Finite ι] {f f' : ι → ℝ → ℝ} {T B : ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Icc 0 T))
    (hf_deriv : ∀ i, ∀ t ∈ Ioc 0 T, HasDerivAt (f i) (f' i t) t)
    (hf0 : ∀ i, B < f i 0)
    (hmin : ∀ t ∈ Ioc 0 T, ∀ i, (∀ j, B ≤ f j t) → f i t = B → 0 < f' i t) :
    ∀ t ∈ Icc 0 T, ∀ i, B < f i t := by
  have h := forall_lt_of_hasDerivAt_at_max (f := fun i t ↦ -f i t) (f' := fun i t ↦ -f' i t)
    (T := T) (B := -B) (fun i ↦ (hf_cont i).neg) (fun i t ht ↦ (hf_deriv i t ht).neg)
    (fun i ↦ neg_lt_neg (hf0 i)) (fun t ht i hle heq ↦ neg_lt_zero.mpr <|
      hmin t ht i (fun j ↦ neg_le_neg_iff.mp (hle j)) (neg_injective (by simpa using heq)))
  exact fun t ht i ↦ neg_lt_neg_iff.mp (h t ht i)

/-- Global `[0, ∞)` version of
`Papers.arxiv_2112_14272.forall_gt_of_hasDerivAt_at_min`. -/
theorem forall_gt_of_hasDerivAt_at_min_Ici [Finite ι] {f f' : ι → ℝ → ℝ} {B : ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ici 0))
    (hf_deriv : ∀ i, ∀ t > 0, HasDerivAt (f i) (f' i t) t)
    (hf0 : ∀ i, B < f i 0)
    (hmin : ∀ t > 0, ∀ i, (∀ j, B ≤ f j t) → f i t = B → 0 < f' i t) :
    ∀ t ≥ 0, ∀ i, B < f i t := by
  intro t ht i
  exact forall_gt_of_hasDerivAt_at_min (T := t)
    (fun j ↦ (hf_cont j).mono fun _ hs ↦ hs.1)
    (fun j s hs ↦ hf_deriv j s hs.1)
    hf0 (fun s hs ↦ hmin s hs.1) t ⟨ht, le_rfl⟩ i

/-- Exponential upper bound for a finite family whose pointwise maximum satisfies `f' ≤ -a f + b`
with `a > 0`. -/
theorem forall_le_exp_of_hasDerivAt_at_max [Fintype ι] [Nonempty ι] {f f' : ι → ℝ → ℝ}
    {a b : ℝ} (ha : 0 < a)
    (hf_cont : ∀ i, ContinuousOn (f i) (Ici 0))
    (hf_deriv : ∀ i, ∀ t > 0, HasDerivAt (f i) (f' i t) t)
    (hmax : ∀ t > 0, ∀ i,
      f i t = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j t) →
      f' i t ≤ -a * f i t + b) :
    ∀ t ≥ 0, ∀ i,
      f i t ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j 0) * Real.exp (-a * t) +
        (b / a) * (1 - Real.exp (-a * t)) := by
  intro t ht i
  let M₀ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j 0)
  let Bε : ℝ → ℝ → ℝ := fun ε s ↦
    (M₀ + ε) * Real.exp (-a * s) + ((b + ε) / a) * (1 - Real.exp (-a * s))
  have hlt : ∀ ε > 0, f i t < Bε ε t := by
    intro ε hε
    have hB_deriv (s : ℝ) : HasDerivAt (Bε ε) (-a * Bε ε s + (b + ε)) s := by
      have hexp : HasDerivAt (fun u ↦ Real.exp (-a * u)) ((-a) * Real.exp (-a * s)) s := by
        convert! (Real.hasDerivAt_exp (-a * s)).comp s ((hasDerivAt_id s).const_mul (-a)) using 1
        ring
      have hB_eq : -a * Bε ε s + (b + ε) =
          (M₀ + ε) * ((-a) * Real.exp (-a * s)) +
            ((b + ε) / a) * (0 - (-a) * Real.exp (-a * s)) := by
        simp only [Bε]
        have ha0 : a ≠ 0 := ha.ne'
        field_simp
        ring
      rw [hB_eq]
      exact (hexp.const_mul (M₀ + ε)).add
        (((hasDerivAt_const s 1).sub hexp).const_mul ((b + ε) / a))
    have hB_cont : Continuous (Bε ε) := by
      simp only [Bε]
      fun_prop
    have h_lt_sub := forall_lt_of_hasDerivAt_at_max
      (f := fun j s ↦ f j s - Bε ε s)
      (f' := fun j s ↦ f' j s - (-a * Bε ε s + (b + ε))) (T := t) (B := 0)
      (fun j ↦ ((hf_cont j).mono fun x (hx : x ∈ Icc 0 t) ↦ hx.1).sub hB_cont.continuousOn)
      (fun j s hs ↦ (hf_deriv j s hs.1).sub (hB_deriv s))
      (fun j ↦ by
        have hle0 : f j 0 ≤ M₀ := Finset.le_sup' (fun k ↦ f k 0) (Finset.mem_univ j)
        simp only [Bε, mul_zero, Real.exp_zero, mul_one, sub_self, add_zero]
        linarith)
      (fun s hs j hj_le hj_eq ↦ by
        have hj_val : f j s = Bε ε s := sub_eq_zero.mp hj_eq
        have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun k ↦ f k s) ≤ f j s :=
          Finset.sup'_le _ _ fun k _ ↦ by linarith [hj_le k]
        have hj_sup : f j s = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ f k s) :=
          le_antisymm (Finset.le_sup' (fun k ↦ f k s) (Finset.mem_univ j)) hsup_le
        have hdj := hmax s hs.1 j hj_sup
        rw [hj_val] at hdj
        linarith)
      t ⟨ht, le_rfl⟩ i
    exact sub_lt_zero.mp h_lt_sub
  have htend : Tendsto (fun ε ↦ Bε ε t) (𝓝[>] 0)
      (𝓝 (M₀ * Real.exp (-a * t) + (b / a) * (1 - Real.exp (-a * t)))) := by
    have hcont : Continuous (fun ε ↦ Bε ε t) := by
      simp only [Bε]
      fun_prop
    have h0 : Bε 0 t = M₀ * Real.exp (-a * t) + (b / a) * (1 - Real.exp (-a * t)) := by
      simp [Bε]
    rw [← h0]
    exact (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f i t ≤ Bε ε t :=
    eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (hlt ε hε).le
  exact ge_of_tendsto htend hev

/-- Exponential lower bound for a finite family whose pointwise minimum satisfies `-a f + b ≤ f'`
with `a > 0`. -/
theorem forall_ge_exp_of_hasDerivAt_at_min [Fintype ι] [Nonempty ι] {f f' : ι → ℝ → ℝ}
    {a b : ℝ} (ha : 0 < a)
    (hf_cont : ∀ i, ContinuousOn (f i) (Ici 0))
    (hf_deriv : ∀ i, ∀ t > 0, HasDerivAt (f i) (f' i t) t)
    (hmin : ∀ t > 0, ∀ i,
      f i t = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f j t) →
      -a * f i t + b ≤ f' i t) :
    ∀ t ≥ 0, ∀ i,
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f j 0) * Real.exp (-a * t) +
        (b / a) * (1 - Real.exp (-a * t)) ≤ f i t := by
  have hneg_sup (s : ℝ) :
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -f j s) =
        -Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f j s) := by
    refine le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ neg_le_neg (Finset.inf'_le _ (Finset.mem_univ j)))
      (neg_le.mp (Finset.le_inf' _ _ fun j _ ↦
        neg_le.mp (Finset.le_sup' (fun k ↦ -f k s) (Finset.mem_univ j))))
  have h := forall_le_exp_of_hasDerivAt_at_max (f := fun i t ↦ -f i t)
    (f' := fun i t ↦ -f' i t) (a := a) (b := -b) ha
    (fun i ↦ (hf_cont i).neg) (fun i t ht ↦ (hf_deriv i t ht).neg)
    (fun t ht i heq ↦ by
      rw [hneg_sup] at heq
      have hmin_i := hmin t ht i (neg_injective heq)
      linarith)
  intro t ht i
  have ht_le := h t ht i
  rw [hneg_sup] at ht_le
  have hrewrite :
      -Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f j 0) * Real.exp (-a * t) +
        (-b / a) * (1 - Real.exp (-a * t)) =
      -(Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f j 0) * Real.exp (-a * t) +
        (b / a) * (1 - Real.exp (-a * t))) := by
    ring
  rw [hrewrite] at ht_le
  exact neg_le_neg_iff.mp ht_le

/-- Finite-time entrance and trapping lemma: if a finite family remains strictly below `B` on
`[0, ∞)` and any member attaining the maximum at level `≥ C` has derivative at most `-δ < 0`,
then the entire family enters `(-∞, C)` in finite time and stays there forever. -/
theorem exists_forall_lt_of_hasDerivAt_at_max_neg [Fintype ι] [Nonempty ι] {f f' : ι → ℝ → ℝ}
    {B C δ : ℝ} (hδ : 0 < δ)
    (hf_cont : ∀ i, ContinuousOn (f i) (Ici 0))
    (hf_deriv : ∀ i, ∀ t > 0, HasDerivAt (f i) (f' i t) t)
    (hbound : ∀ t ≥ 0, ∀ i, f i t < B)
    (hneg : ∀ t > 0, ∀ i, C ≤ f i t →
      f i t = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j t) → f' i t ≤ -δ) :
    ∃ T ≥ 0, ∀ t ≥ T, ∀ i, f i t < C := by
  by_cases hBC : B ≤ C
  · exact ⟨0, le_rfl, fun t ht i ↦ (hbound t ht i).trans_le hBC⟩
  · have hCB : 0 < B - C := sub_pos.mpr (not_le.mp hBC)
    let T := 2 * (B - C) / δ
    have hT_pos : 0 < T := by positivity
    let L : ℝ → ℝ := fun s ↦ B - (δ / 2) * s
    have hL_deriv (s : ℝ) : HasDerivAt L (-(δ / 2)) s := by
      convert! (hasDerivAt_const s B).sub ((hasDerivAt_id s).const_mul (δ / 2)) using 1
      ring
    have hL_cont : Continuous L := by
      simp only [L]
      fun_prop
    have hT_lt : ∀ i, f i T < C := by
      have h_sub := forall_lt_of_hasDerivAt_at_max
        (f := fun i s ↦ f i s - L s)
        (f' := fun i s ↦ f' i s - (-(δ / 2))) (T := T) (B := 0)
        (fun i ↦ ((hf_cont i).mono fun x (hx : x ∈ Icc 0 T) ↦ hx.1).sub hL_cont.continuousOn)
        (fun i s hs ↦ (hf_deriv i s hs.1).sub (hL_deriv s))
        (fun i ↦ by
          simpa [L] using sub_neg.mpr (hbound 0 le_rfl i))
        (fun s hs i hj_le hj_eq ↦ by
          have hi_eq : f i s = L s := sub_eq_zero.mp hj_eq
          dsimp [L] at hi_eq
          have hC_le : C ≤ f i s := by
            rw [hi_eq]
            have hs_le : (δ / 2) * s ≤ (δ / 2) * T :=
              mul_le_mul_of_nonneg_left hs.2 (by positivity)
            have hT_eq : (δ / 2) * T = B - C := by
              simp only [T]
              field_simp
            linarith
          have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j s) ≤ f i s :=
            Finset.sup'_le _ _ fun j _ ↦ by linarith [hj_le j]
          have hi_sup : f i s = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j s) :=
            le_antisymm (Finset.le_sup' (fun j ↦ f j s) (Finset.mem_univ i)) hsup_le
          have hdi := hneg s hs.1 i hC_le hi_sup
          linarith)
        T ⟨hT_pos.le, le_rfl⟩
      intro i
      have hLT : L T = C := by
        simp only [L, T]
        field_simp
        ring
      linarith [h_sub i]
    have h_stay := forall_lt_of_hasDerivAt_at_max_Ici
      (f := fun i s ↦ f i (T + s)) (f' := fun i s ↦ f' i (T + s)) (B := C)
      (fun i ↦ (hf_cont i).comp (by fun_prop : ContinuousOn (fun s ↦ T + s) (Ici 0))
        fun s (hs : 0 ≤ s) ↦ add_nonneg hT_pos.le hs)
      (fun i s hs ↦ by
        simpa [Function.comp_def, mul_one] using
          (hf_deriv i (T + s) (by linarith [hT_pos, show 0 < s from hs])).comp s
            ((hasDerivAt_id s).const_add T))
      (fun i ↦ by simpa using hT_lt i)
      (fun s hs i hj_le hj_eq ↦ by
        have hsup_le :
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j (T + s)) ≤ f i (T + s) :=
          Finset.sup'_le _ _ fun j _ ↦ by linarith [hj_le j]
        have hi_sup : f i (T + s) =
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j (T + s)) :=
          le_antisymm (Finset.le_sup' (fun j ↦ f j (T + s)) (Finset.mem_univ i)) hsup_le
        have hdi := hneg (T + s) (by linarith [hT_pos, show 0 < s from hs]) i hj_eq.ge hi_sup
        linarith [hδ, hdi])
    refine ⟨T, hT_pos.le, fun t ht i ↦ ?_⟩
    have hsub := h_stay (t - T) (sub_nonneg.mpr ht) i
    simpa [add_sub_cancel] using hsub

/-- Dual finite-time entrance and trapping lemma for lower bounds. -/
theorem exists_forall_gt_of_hasDerivAt_at_min_pos [Fintype ι] [Nonempty ι] {f f' : ι → ℝ → ℝ}
    {B C δ : ℝ} (hδ : 0 < δ)
    (hf_cont : ∀ i, ContinuousOn (f i) (Ici 0))
    (hf_deriv : ∀ i, ∀ t > 0, HasDerivAt (f i) (f' i t) t)
    (hbound : ∀ t ≥ 0, ∀ i, B < f i t)
    (hpos : ∀ t > 0, ∀ i, f i t ≤ C →
      f i t = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f j t) → δ ≤ f' i t) :
    ∃ T ≥ 0, ∀ t ≥ T, ∀ i, C < f i t := by
  have hneg_sup (s : ℝ) :
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -f j s) =
        -Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f j s) := by
    refine le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ neg_le_neg (Finset.inf'_le _ (Finset.mem_univ j)))
      (neg_le.mp (Finset.le_inf' _ _ fun j _ ↦
        neg_le.mp (Finset.le_sup' (fun k ↦ -f k s) (Finset.mem_univ j))))
  obtain ⟨T, hT0, hT⟩ := exists_forall_lt_of_hasDerivAt_at_max_neg
    (f := fun i t ↦ -f i t) (f' := fun i t ↦ -f' i t) (B := -B) (C := -C) hδ
    (fun i ↦ (hf_cont i).neg) (fun i t ht ↦ (hf_deriv i t ht).neg)
    (fun t ht i ↦ neg_lt_neg (hbound t ht i))
    (fun t ht i hle heq ↦ by
      rw [hneg_sup] at heq
      exact neg_le_neg (hpos t ht i (neg_le_neg_iff.mp hle) (neg_injective heq)))
  exact ⟨T, hT0, fun t ht i ↦ neg_lt_neg_iff.mp (hT t ht i)⟩

end ODEComparison

section OrthogonalMatrixInequalities

variable {l m n : Type*}

private lemma frobenius_norm_sq_eq_trace_mul_transpose [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]

/-- Right multiplication by an orthogonal matrix preserves the Frobenius norm. -/
theorem frobenius_norm_mul_orthogonal_right [Fintype l] [Fintype m] [DecidableEq m]
    (A : Matrix l m ℝ) {Q : Matrix m m ℝ} (hQ : Q * Qᵀ = 1) :
    ‖A * Q‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_mul_transpose, frobenius_norm_sq_eq_trace_mul_transpose,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ Aᵀ, hQ, Matrix.one_mul]

/-- Left multiplication by an orthogonal matrix preserves the Frobenius norm. -/
theorem frobenius_norm_orthogonal_left_mul [Fintype m] [DecidableEq m] [Fintype n]
    {Q : Matrix m m ℝ} (hQ : Q * Qᵀ = 1) (A : Matrix m n ℝ) :
    ‖Q * A‖ = ‖A‖ := by
  rw [← Matrix.frobenius_norm_transpose (Q * A), ← Matrix.frobenius_norm_transpose A,
    Matrix.transpose_mul]
  have hQtQ : Qᵀ * Qᵀᵀ = 1 := by
    simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hQ
  exact frobenius_norm_mul_orthogonal_right Aᵀ hQtQ

/-- For orthogonal `V`, `‖U - V‖ = ‖1 - U * Vᵀ‖` in the Frobenius norm. -/
theorem frobenius_norm_sub_eq_one_sub_mul_transpose [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) {V : Matrix n n ℝ} (hV : V * Vᵀ = 1) :
    ‖U - V‖ = ‖(1 : Matrix n n ℝ) - U * Vᵀ‖ := by
  have hVtV : Vᵀ * V = 1 := mul_eq_one_comm.mp hV
  have h_eq : U - V = (U * Vᵀ - 1) * V := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hVtV, Matrix.mul_one]
  rw [h_eq, frobenius_norm_mul_orthogonal_right _ hV, norm_sub_rev]

/-- For an orthogonal matrix `G : Matrix n n ℝ`, `‖1 - G‖² = 2 * card n - 2 * G.trace`. -/
theorem frobenius_norm_one_sub_sq [Fintype n] [DecidableEq n] {G : Matrix n n ℝ}
    (hG : G * Gᵀ = 1) :
    ‖(1 : Matrix n n ℝ) - G‖ ^ 2 = 2 * Fintype.card n - 2 * G.trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one]
  have hGtG : (Gᵀ * G).trace = Fintype.card n := by
    rw [Matrix.trace_mul_comm, hG, Matrix.trace_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_one, Matrix.trace_transpose, hGtG]
  ring

private lemma trace_mul_spectral [Fintype n] [DecidableEq n] {P Q : Matrix n n ℝ}
    (hP : P.PosSemidef) :
    let U : Matrix n n ℝ := hP.isHermitian.eigenvectorUnitary
    (P * Q).trace =
      ∑ i, hP.isHermitian.eigenvalues i * (Uᴴ * Q * U) i i := by
  let U : Matrix n n ℝ := hP.isHermitian.eigenvectorUnitary
  let lam : n → ℝ := hP.isHermitian.eigenvalues
  have hspec : P = U * Matrix.diagonal lam * Uᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.id_comp] using hP.isHermitian.spectral_theorem
  calc
    (P * Q).trace
        = (U * (Matrix.diagonal lam * (Uᴴ * Q))).trace := by
          rw [hspec]
          simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal lam * (Uᴴ * Q) * U).trace :=
          Matrix.trace_mul_comm U _
    _ = (Matrix.diagonal lam * (Uᴴ * Q * U)).trace := by
          simp only [Matrix.mul_assoc]
    _ = ∑ i, lam i * (Uᴴ * Q * U) i i := by
          simp [Matrix.trace, Matrix.diagonal_mul]

/-- The trace of a product of two real positive-semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef [Fintype n] {P Q : Matrix n n ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  classical
  let U : Matrix n n ℝ := hP.isHermitian.eigenvectorUnitary
  have hQ' : (Uᴴ * Q * U).PosSemidef := hQ.conjTranspose_mul_mul_same U
  rw [trace_mul_spectral hP]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP.eigenvalues_nonneg i) (hQ'.diag_nonneg)

/-- For real positive-semidefinite matrices `P` and `Q`, `(P * Q).trace ≤ P.trace * Q.trace`. -/
theorem trace_mul_le_trace_mul_trace_of_posSemidef [Fintype n] {P Q : Matrix n n ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (P * Q).trace ≤ P.trace * Q.trace := by
  classical
  let U : Matrix n n ℝ := hP.isHermitian.eigenvectorUnitary
  let Q' : Matrix n n ℝ := Uᴴ * Q * U
  have hQ' : Q'.PosSemidef := hQ.conjTranspose_mul_mul_same U
  have hUU : U * Uᴴ = 1 := by
    have h := Unitary.coe_mul_star_self hP.isHermitian.eigenvectorUnitary
    simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose] at h
    exact h
  have htrQ : Q'.trace = Q.trace := by
    dsimp [Q']
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  have htrP : P.trace = ∑ i, hP.isHermitian.eigenvalues i := by
    simpa using hP.isHermitian.trace_eq_sum_eigenvalues
  rw [trace_mul_spectral hP, htrP, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hP.eigenvalues_nonneg i)
  rw [← htrQ]
  exact Finset.single_le_sum (fun j _ ↦ hQ'.diag_nonneg (i := j)) (Finset.mem_univ i)

/-- The Ha–Ryoo trace lower bound for orthogonal matrices `R₁`, `R₂`:
`(‖1 - R₁ * R₂‖² - ‖1 - R₂‖²) + (1 - ‖1 - R₁ * R₂‖² / 2) * ‖1 - R₁‖² ≤ tr(R₂ - R₁ * (R₁ * R₂))`. -/
theorem trace_sub_mul_sq_ge_haRyoo [Fintype n] [DecidableEq n] {R₁ R₂ : Matrix n n ℝ}
    (hR₁ : R₁ * R₁ᵀ = 1) (hR₂ : R₂ * R₂ᵀ = 1) :
    (‖(1 : Matrix n n ℝ) - R₁ * R₂‖ ^ 2 - ‖(1 : Matrix n n ℝ) - R₂‖ ^ 2) +
        (1 - ‖(1 : Matrix n n ℝ) - R₁ * R₂‖ ^ 2 / 2) * ‖(1 : Matrix n n ℝ) - R₁‖ ^ 2 ≤
      (R₂ - R₁ * (R₁ * R₂)).trace := by
  let C := R₁ * R₂
  have hC : C * Cᵀ = 1 := by
    dsimp [C]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R₂ R₂ᵀ R₁ᵀ, hR₂,
      Matrix.one_mul, hR₁]
  have hR₁t : R₁ᵀ * R₁ = 1 := mul_eq_one_comm.mp hR₁
  have hCtC : Cᵀ * C = 1 := mul_eq_one_comm.mp hC
  let P : Matrix n n ℝ := (1 - R₁)ᵀ * (1 - R₁)
  let Q : Matrix n n ℝ := (1 - C)ᵀ * (1 - C)
  have hP : P.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - R₁)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hQ : Q.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - C)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hP_tr : P.trace = ‖(1 : Matrix n n ℝ) - R₁‖ ^ 2 := by
    dsimp [P]
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQ_tr : Q.trace = ‖(1 : Matrix n n ℝ) - C‖ ^ 2 := by
    dsimp [Q]
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hPQ_le := trace_mul_le_trace_mul_trace_of_posSemidef hP hQ
  rw [hP_tr, hQ_tr] at hPQ_le
  have hP_eq : P = (2 : Matrix n n ℝ) - R₁ - R₁ᵀ := by
    dsimp [P]
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hR₁t, ← one_add_one_eq_two]
    abel
  have hQ_eq : Q = (2 : Matrix n n ℝ) - C - Cᵀ := by
    dsimp [Q]
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hCtC, ← one_add_one_eq_two]
    abel
  have htr1 : (R₁ᵀ * C).trace = R₂.trace := by
    dsimp [C]
    rw [← Matrix.mul_assoc, hR₁t, Matrix.one_mul]
  have htr2 : (R₁ * Cᵀ).trace = R₂.trace := by
    rw [← Matrix.trace_transpose (R₁ * Cᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm, htr1]
  have htr3 : (R₁ᵀ * Cᵀ).trace = (R₁ * C).trace := by
    rw [← Matrix.trace_transpose (R₁ᵀ * Cᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.trace_mul_comm]
  have hPQ_tr : (P * Q).trace =
      4 * Fintype.card n - 4 * R₁.trace - 4 * C.trace + 2 * R₂.trace + 2 * (R₁ * C).trace := by
    rw [hP_eq, hQ_eq]
    have h2 : (2 : Matrix n n ℝ) = (2 : ℝ) • (1 : Matrix n n ℝ) := by
      ext i j
      simp [Matrix.ofNat_apply, Matrix.one_apply]
    simp only [Matrix.sub_mul, Matrix.mul_sub, h2, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_one, Matrix.trace_transpose, htr1, htr2, htr3, smul_eq_mul]
    ring
  have hn1 := frobenius_norm_one_sub_sq hR₁
  have hn2 := frobenius_norm_one_sub_sq hR₂
  have hnC := frobenius_norm_one_sub_sq hC
  rw [Matrix.trace_sub]
  dsimp [C] at hPQ_le hPQ_tr hnC
  linarith

/-- Symmetric right-handed Ha–Ryoo trace lower bound for orthogonal matrices `R₁`, `R₂`:
`(‖1 - R₁ * R₂‖² - ‖1 - R₁‖²) + (1 - ‖1 - R₁ * R₂‖² / 2) * ‖1 - R₂‖² ≤ tr(R₁ - (R₁ * R₂) * R₂)`. -/
theorem trace_sub_mul_sq_ge_haRyoo_right [Fintype n] [DecidableEq n] {R₁ R₂ : Matrix n n ℝ}
    (hR₁ : R₁ * R₁ᵀ = 1) (hR₂ : R₂ * R₂ᵀ = 1) :
    (‖(1 : Matrix n n ℝ) - R₁ * R₂‖ ^ 2 - ‖(1 : Matrix n n ℝ) - R₁‖ ^ 2) +
        (1 - ‖(1 : Matrix n n ℝ) - R₁ * R₂‖ ^ 2 / 2) * ‖(1 : Matrix n n ℝ) - R₂‖ ^ 2 ≤
      (R₁ - (R₁ * R₂) * R₂).trace := by
  have hR₂' : R₂ᵀ * R₂ᵀᵀ = 1 := by
    simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hR₂
  have hR₁' : R₁ᵀ * R₁ᵀᵀ = 1 := by
    simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hR₁
  have h := trace_sub_mul_sq_ge_haRyoo hR₂' hR₁'
  have hmul_tr : R₂ᵀ * R₁ᵀ = (R₁ * R₂)ᵀ := (Matrix.transpose_mul R₁ R₂).symm
  have hnormC : ‖(1 : Matrix n n ℝ) - R₂ᵀ * R₁ᵀ‖ = ‖(1 : Matrix n n ℝ) - R₁ * R₂‖ := by
    rw [hmul_tr, ← Matrix.frobenius_norm_transpose, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose]
  have hnorm1 : ‖(1 : Matrix n n ℝ) - R₁ᵀ‖ = ‖(1 : Matrix n n ℝ) - R₁‖ := by
    rw [← Matrix.frobenius_norm_transpose, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose]
  have hnorm2 : ‖(1 : Matrix n n ℝ) - R₂ᵀ‖ = ‖(1 : Matrix n n ℝ) - R₂‖ := by
    rw [← Matrix.frobenius_norm_transpose, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose]
  have htr : (R₁ᵀ - R₂ᵀ * (R₂ᵀ * R₁ᵀ)).trace = (R₁ - (R₁ * R₂) * R₂).trace := by
    rw [← Matrix.trace_transpose (R₁ - (R₁ * R₂) * R₂), Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_mul]
  simpa only [hnormC, hnorm1, hnorm2, htr] using h

/-- Cauchy–Schwarz bound for the trace of a product of two real matrices in the Frobenius norm. -/
theorem abs_trace_mul_le_frobenius [Fintype m] [Fintype n] (A : Matrix m n ℝ) (B : Matrix n m ℝ) :
    |(A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have h_eq : (A * B).trace = ⟪Aᵀ, B⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [h_eq, ← Matrix.frobenius_norm_transpose A]
  exact abs_real_inner_le_norm Aᵀ B

/-- Skew-symmetric trace inequality: if `Aᵀ = -A`, then `|(G * A).trace| ≤ ‖1 - G‖ * ‖A‖`. -/
theorem abs_trace_mul_skew_le [Fintype n] [DecidableEq n] (G : Matrix n n ℝ) {A : Matrix n n ℝ}
    (hA : Aᵀ = -A) :
    |(G * A).trace| ≤ ‖(1 : Matrix n n ℝ) - G‖ * ‖A‖ := by
  have hAtr : A.trace = 0 := by
    have h : A.trace = -A.trace := by
      calc
        A.trace = Aᵀ.trace := (Matrix.trace_transpose A).symm
        _ = (-A).trace := by rw [hA]
        _ = -A.trace := Matrix.trace_neg A
    linarith
  have h_eq : |(G * A).trace| = |(((1 : Matrix n n ℝ) - G) * A).trace| := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hAtr, zero_sub, abs_neg]
  rw [h_eq]
  exact abs_trace_mul_le_frobenius (1 - G) A

/-- The Frobenius norm bounds the `ℓ²` operator norm of `A.toEuclideanLin`. -/
theorem norm_toEuclideanLin_le_frobenius_mul [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (y : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    frobenius_norm_sq_eq_trace_mul_transpose]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ y j)

/-- Unit-sphere Cauchy–Schwarz bound for `|⟪x, A.toEuclideanLin y⟫_ℝ|`. -/
theorem abs_inner_toEuclideanLin_le [Fintype m] [Fintype n] [DecidableEq n]
    {x : EuclideanSpace ℝ m} {y : EuclideanSpace ℝ n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (A : Matrix m n ℝ) :
    |⟪x, A.toEuclideanLin y⟫_ℝ| ≤ ‖A‖ := by
  calc
    |⟪x, A.toEuclideanLin y⟫_ℝ| ≤ ‖x‖ * ‖A.toEuclideanLin y‖ := abs_real_inner_le_norm x _
    _ ≤ ‖x‖ * (‖A‖ * ‖y‖) := mul_le_mul_of_nonneg_left
        (norm_toEuclideanLin_le_frobenius_mul A y) (norm_nonneg x)
    _ = ‖A‖ := by simp [hx, hy]

/-- Skew-symmetric inner-product estimate on `EuclideanSpace ℝ ι`: if `‖y‖ = 1` and `Ωᵀ = -Ω`,
then `|⟪x, Ω.toEuclideanLin y⟫_ℝ| ≤ ‖x - y‖ * ‖Ω‖`. -/
theorem abs_inner_skew_le {ι : Type*} [Fintype ι] [DecidableEq ι] {x y : EuclideanSpace ℝ ι}
    (hy : ‖y‖ = 1) {Ω : Matrix ι ι ℝ} (hΩ : Ωᵀ = -Ω) :
    |⟪x, Ω.toEuclideanLin y⟫_ℝ| ≤ ‖x - y‖ * ‖Ω‖ := by
  have h_self : ⟪y, Ω.toEuclideanLin y⟫_ℝ = 0 := by
    have h_neg : ⟪y, Ω.toEuclideanLin y⟫_ℝ = -⟪y, Ω.toEuclideanLin y⟫_ℝ := by
      calc
        ⟪y, Ω.toEuclideanLin y⟫_ℝ = ⟪Ω.toEuclideanLin y, y⟫_ℝ := real_inner_comm _ _
        _ = ⟪y, Ω.toEuclideanLin.adjoint y⟫_ℝ :=
          (LinearMap.adjoint_inner_right Ω.toEuclideanLin y y).symm
        _ = ⟪y, (-Ω).toEuclideanLin y⟫_ℝ := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            Matrix.conjTranspose_eq_transpose_of_trivial, hΩ]
        _ = -⟪y, Ω.toEuclideanLin y⟫_ℝ := by simp [inner_neg_right]
    linarith
  have h_diff : ⟪x, Ω.toEuclideanLin y⟫_ℝ = ⟪x - y, Ω.toEuclideanLin y⟫_ℝ := by
    rw [inner_sub_left, h_self, sub_zero]
  rw [h_diff]
  calc
    |⟪x - y, Ω.toEuclideanLin y⟫_ℝ| ≤ ‖x - y‖ * ‖Ω.toEuclideanLin y‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖x - y‖ * (‖Ω‖ * ‖y‖) := mul_le_mul_of_nonneg_left
        (norm_toEuclideanLin_le_frobenius_mul Ω y) (norm_nonneg _)
    _ = ‖x - y‖ * ‖Ω‖ := by simp [hy]

end OrthogonalMatrixInequalities

section IntegrableForcing

/-- If a nonnegative continuous function `y` on `[0, ∞)` is differentiable on `(0, ∞)` and
satisfies `y' t ≤ -a * y t + f t` with `a > 0`, `f ≥ 0`, and `IntegrableOn f (Ici 0) volume`,
then `y t → 0` as `t → ∞` and `IntegrableOn y (Ici 0) volume` (Cho–Ha–Huang–Jin–Ko Lemma A.1). -/
theorem tendsto_zero_of_hasDerivAt_le_neg_mul_add_integrable {y y' f : ℝ → ℝ} {a : ℝ}
    (hy_cont : ContinuousOn y (Ici 0))
    (hy_nonneg : ∀ t ≥ 0, 0 ≤ y t)
    (hy_deriv : ∀ t > 0, HasDerivAt y (y' t) t)
    (ha : 0 < a)
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t)
    (hf_int : IntegrableOn f (Ici 0) volume)
    (hineq : ∀ t > 0, y' t ≤ -a * y t + f t) :
    Tendsto y atTop (𝓝 0) ∧ IntegrableOn y (Ici 0) volume := by
  have h_bound {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      y t ≤ Real.exp (-a * (t - s)) * y s + ∫ r in Ici s, f r := by
    let g : ℝ → ℝ := fun r ↦ Real.exp (a * r) * y r
    let g' : ℝ → ℝ := fun r ↦ Real.exp (a * r) * (y' r + a * y r)
    let φ : ℝ → ℝ := fun r ↦ Real.exp (a * r) * f r
    have hg_cont : ContinuousOn g (Icc s t) :=
      (Continuous.continuousOn (by fun_prop)).mul
        (hy_cont.mono fun r (hr : r ∈ Icc s t) ↦ hs.trans hr.1)
    have hg_deriv : ∀ r ∈ Ioo s t, HasDerivWithinAt g (g' r) (Ioi r) r := by
      intro r hr
      have hr_pos : 0 < r := hs.trans_lt hr.1
      have hexp : HasDerivAt (fun u ↦ Real.exp (a * u)) (a * Real.exp (a * r)) r := by
        convert! (Real.hasDerivAt_exp (a * r)).comp r ((hasDerivAt_id r).const_mul a) using 1
        ring
      have hmul := hexp.mul (hy_deriv r hr_pos)
      have hg'_eq : g' r = a * Real.exp (a * r) * y r + Real.exp (a * r) * y' r := by
        simp only [g']
        ring
      rw [hg'_eq]
      exact hmul.hasDerivWithinAt
    have hφ_int : IntegrableOn φ (Icc s t) volume := by
      have hf_Icc : IntegrableOn f (Icc s t) volume :=
        hf_int.mono_set fun r (hr : r ∈ Icc s t) ↦ hs.trans hr.1
      have hbdd : ContinuousOn (fun r ↦ Real.exp (a * r)) (Icc s t) := by fun_prop
      exact MeasureTheory.Integrable.bdd_mul hf_Icc (hbdd.aestronglyMeasurable measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 ha.le))
    have hφg : ∀ r ∈ Ioo s t, g' r ≤ φ r := by
      intro r hr
      have hr_pos : 0 < r := hs.trans_lt hr.1
      exact mul_le_mul_of_nonneg_left (by linarith [hineq r hr_pos]) (Real.exp_pos _).le
    have h_sub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
      hst hg_cont hg_deriv hφ_int hφg
    have h_int_exp : (∫ r in s..t, φ r) ≤ Real.exp (a * t) * ∫ r in Ici s, f r := by
      have hf_Ioc : IntegrableOn f (Ioc s t) volume :=
        hf_int.mono_set fun r (hr : r ∈ Ioc s t) ↦ hs.trans hr.1.le
      have hφ_ii : IntervalIntegrable φ volume s t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
          (hφ_int.mono_set Ioc_subset_Icc_self)
      have hf_ii : IntervalIntegrable (fun r ↦ Real.exp (a * t) * f r) volume s t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
          (hf_Ioc.const_mul (Real.exp (a * t)))
      have h_le_exp : (∫ r in s..t, φ r) ≤ ∫ r in s..t, Real.exp (a * t) * f r := by
        refine intervalIntegral.integral_mono_on hst hφ_ii hf_ii fun r hr ↦
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 ha.le))
            (hf_nonneg r (hs.trans hr.1))
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hst,
        intervalIntegral.integral_of_le hst] at h_le_exp
      rw [intervalIntegral.integral_of_le hst]
      refine h_le_exp.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      exact setIntegral_mono_set (hf_int.mono_set (Ici_subset_Ici.mpr hs))
        (ae_restrict_of_forall_mem measurableSet_Ici fun r hr ↦ hf_nonneg r (hs.trans hr))
        (Eventually.of_forall fun _ hx ↦ hx.1.le)
    have h_tot : g t - g s ≤ Real.exp (a * t) * ∫ r in Ici s, f r := h_sub.trans h_int_exp
    have h_div : y t ≤ Real.exp (-(a * t)) * g s + ∫ r in Ici s, f r := by
      have h_mul := mul_le_mul_of_nonneg_left h_tot (Real.exp_pos (-(a * t))).le
      have h_exp_id (u : ℝ) : Real.exp (-(a * t)) * (Real.exp (a * t) * u) = u := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      simpa only [g, mul_sub, h_exp_id, sub_le_iff_le_add'] using h_mul
    refine h_div.trans_eq (congrArg (· + ∫ r in Ici s, f r) ?_)
    dsimp [g]
    calc
      Real.exp (-(a * t)) * (Real.exp (a * s) * y s)
          = (Real.exp (-(a * t)) * Real.exp (a * s)) * y s := by ring
      _ = Real.exp (-a * (t - s)) * y s := by
          rw [← Real.exp_add]
          congr 2
          ring
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have h_tail : Tendsto (fun s ↦ ∫ r in Ici s, f r) atTop (𝓝 0) :=
      MeasureTheory.tendsto_integral_Ici_zero tendsto_id
    obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp h_tail (ε / 2) (half_pos hε)
    let s := max 0 s₀
    have hs0 : 0 ≤ s := le_max_left 0 s₀
    have h_int_lt : ∫ r in Ici s, f r < ε / 2 := by
      have hdist := hs₀ s (le_max_right 0 s₀)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ici
        fun r hr ↦ hf_nonneg r (hs0.trans hr))] at hdist
    have h_exp_tend : Tendsto (fun t ↦ Real.exp (-a * (t - s)) * y s) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ -a * (t - s)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
          (tendsto_atTop_add_const_right _ (-s) tendsto_id)
      simpa using (Real.tendsto_exp_atBot.comp h1).mul_const (y s)
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp h_exp_tend (ε / 2) (half_pos hε)
    refine ⟨max s T₀, fun t ht ↦ ?_⟩
    have hst : s ≤ t := (le_max_left s T₀).trans ht
    have ht0 : 0 ≤ t := hs0.trans hst
    have hexp_lt : Real.exp (-a * (t - s)) * y s < ε / 2 := by
      have hdist := hT₀ t ((le_max_right s T₀).trans ht)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hy_nonneg s hs0))]
        at hdist
    have hyt := h_bound hs0 hst
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hy_nonneg t ht0)]
    linarith
  · have hy_ioi : IntegrableOn y (Ioi 0) volume := by
      refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
        ((y 0 + ∫ r in Ici 0, f r) / a) 0 (b := fun n : ℕ ↦ (n : ℝ))
        (fun n ↦ (hy_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
      have ht0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      let Z : ℝ → ℝ := fun r ↦ y r + a * ∫ u in (0 : ℝ)..r, y u
      have hY_cont : ContinuousOn (fun r ↦ ∫ u in (0 : ℝ)..r, y u) (Icc 0 (n : ℝ)) :=
        uIcc_of_le ht0 ▸ intervalIntegral.continuousOn_primitive_interval
          (uIcc_of_le ht0 ▸ (hy_cont.mono Icc_subset_Ici_self).integrableOn_Icc)
      have hZ_cont : ContinuousOn Z (Icc 0 (n : ℝ)) :=
        (hy_cont.mono Icc_subset_Ici_self).add (continuousOn_const.mul hY_cont)
      have hZ_deriv : ∀ r ∈ Ioo 0 (n : ℝ), HasDerivWithinAt Z (y' r + a * y r) (Ioi r) r := by
        intro r hr
        have hy_ii : ∀ a' b', a' ∈ Icc 0 (n : ℝ) → b' ∈ Icc 0 (n : ℝ) →
            IntervalIntegrable y volume a' b' := fun a' b' ha' hb' ↦
          (hy_cont.mono ((uIcc_subset_Icc ha' hb').trans Icc_subset_Ici_self)).intervalIntegrable
        have hY_deriv : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, y s) (y r) r :=
          intervalIntegral.integral_hasDerivAt_right
            (hy_ii 0 r ⟨le_rfl, ht0⟩ (Ioo_subset_Icc_self hr))
            ((hy_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr.1)
            (hy_cont.continuousAt (Filter.mem_of_superset (Ioi_mem_nhds hr.1) fun _ h ↦ h.le))
        exact ((hy_deriv r hr.1).add (hY_deriv.const_mul a)).hasDerivWithinAt
      have hf_Icc : IntegrableOn f (Icc 0 (n : ℝ)) volume :=
        hf_int.mono_set Icc_subset_Ici_self
      have hsub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
        ht0 hZ_cont hZ_deriv hf_Icc (fun r hr ↦ by linarith [hineq r hr.1])
      have hf_le : (∫ r in (0 : ℝ)..(n : ℝ), f r) ≤ ∫ r in Ici 0, f r := by
        rw [intervalIntegral.integral_of_le ht0]
        exact setIntegral_mono_set hf_int
          (ae_restrict_of_forall_mem measurableSet_Ici fun r hr ↦ hf_nonneg r hr)
          (Eventually.of_forall fun _ hx ↦ hx.1.le)
      have hZ0 : Z 0 = y 0 := by simp [Z]
      have ha_int : a * ∫ u in (0 : ℝ)..(n : ℝ), y u ≤ y 0 + ∫ r in Ici 0, f r := by
        dsimp [Z] at hsub
        linarith [hy_nonneg n ht0, hZ0, hf_le]
      have hnorm_eq : (∫ u in (0 : ℝ)..(n : ℝ), ‖y u‖) = ∫ u in (0 : ℝ)..(n : ℝ), y u := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
        rw [uIoc_of_le ht0] at hu
        exact Real.norm_of_nonneg (hy_nonneg u hu.1.le)
      rw [hnorm_eq, le_div_iff₀ ha, mul_comm]
      exact ha_int
    exact hy_ioi.congr_set_ae Ioi_ae_eq_Ici.symm

end IntegrableForcing

end Papers.arxiv_2112_14272
