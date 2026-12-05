/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soon-Mo Jung, "Extension of isometries in
   real Hilbert spaces", arXiv:2112.13563 (v1), https://arxiv.org/abs/2112.13563. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13563.FirstOrderExt

/-!
# Higher-Order Generalized Linear Spans, Stabilization, and Completeness

This module formalizes Section 5 of Soon-Mo Jung, *"Extension of isometries in real Hilbert
spaces"* (`arXiv:2112.13563v1`).

We define the iterated $n$th-order generalized linear spans $\mathrm{GS}^n(E, p)$ (`genSpanIter`)
and iterated extensions $F_n$ (`extIter`), together with the canonical radius-independent
second-order span $\mathrm{GS}^2(E, p)$ (`genSpanTwo`) and extension $F_2$ (`extTwo`). We prove
ball-radius independence for all orders, inner-product preservation, $d_a$-isometry, and
linearity of the translated extensions $T_{-f(p)} \circ F_n \circ T_p$, shifted subspace
structure, monotonicity $\mathrm{GS}^n(E, p) \subseteq \mathrm{GS}^{n+1}(E, p)$, the closure
identification $\mathrm{GS}^2(E, p) = \overline{\mathrm{GS}(E, p)}$, index-set invariance under
ball intersection, stabilization $\mathrm{GS}^n(E, p) = \mathrm{GS}^2(E, p)$ and
$F_n = F_2$ for $n \ge 2$ together with completeness of the shifted Hilbert subspaces, and
coordinate-line containment for $\Lambda(\mathrm{GS}^2(E, p))$.

## Main declarations

* `Papers.arxiv_2112_13563.genSpanIter`, `Papers.arxiv_2112_13563.extIter`,
  `Papers.arxiv_2112_13563.genSpanTwo`, `Papers.arxiv_2112_13563.extTwo`:
  iterated generalized linear spans and iterated isometric extensions of order $n$, plus their
  canonical second-order specialization.
* `Papers.arxiv_2112_13563.genSpan_inter_ball_eq`,
  `Papers.arxiv_2112_13563.genSpanIter_eq_of_pos`,
  `Papers.arxiv_2112_13563.genSpanTwo_eq_genSpanIter`,
  `Papers.arxiv_2112_13563.extIter_eq_of_pos`,
  `Papers.arxiv_2112_13563.extTwo_eq_extIter`:
  independence of $\mathrm{GS}^n(E, p)$ and $F_n$ from the positive ball radius $r$.
* `Papers.arxiv_2112_13563.inner_translated_extIter_eq`,
  `Papers.arxiv_2112_13563.isDaIsometryOn_extIter`,
  `Papers.arxiv_2112_13563.extIter_self`,
  `Papers.arxiv_2112_13563.extIter_translated_linear`,
  `Papers.arxiv_2112_13563.inner_translated_extTwo_eq`,
  `Papers.arxiv_2112_13563.isDaIsometryOn_extTwo`:
  inner-product preservation, $d_a$-isometry, and linearity for all orders $n$.
* `Papers.arxiv_2112_13563.genSpanIterSubmodule`,
  `Papers.arxiv_2112_13563.genSpanIterShiftSubmodule`,
  `Papers.arxiv_2112_13563.genSpanTwoSubmodule`,
  `Papers.arxiv_2112_13563.genSpanTwoShiftSubmodule`,
  `Papers.arxiv_2112_13563.genSpanIter_subset_succ`,
  `Papers.arxiv_2112_13563.genSpanIter_mono_nat`,
  `Papers.arxiv_2112_13563.genSpanIter_two_eq_closure`,
  `Papers.arxiv_2112_13563.genSpanTwo_eq_closure`,
  `Papers.arxiv_2112_13563.indexSet_genSpanIter_inter_ball`:
  shifted vector subspaces, inclusion chain, closure identity, and index-set invariance.
* `Papers.arxiv_2112_13563.genSpanIter_eq_two_of_two_le`,
  `Papers.arxiv_2112_13563.extIter_eq_two_of_two_le`,
  `Papers.arxiv_2112_13563.isClosed_genSpanIter`,
  `Papers.arxiv_2112_13563.isClosed_genSpanTwo`,
  `Papers.arxiv_2112_13563.completeSpace_genSpanIterSubmodule`,
  `Papers.arxiv_2112_13563.completeSpace_genSpanTwoSubmodule`,
  `Papers.arxiv_2112_13563.extIter_apply_of_mem_succ`:
  stabilization at $n \ge 2$, completeness of shifted subspaces, and extension compatibility.
* `Papers.arxiv_2112_13563.add_smul_basisVec_mem_genSpanTwo_of_mem_genSpanTwo`,
  `Papers.arxiv_2112_13563.add_smul_basisVec_mem_genSpanTwo`:
  coordinate-line containment for $\Lambda(\mathrm{GS}^2(E, p))$.

## Source correspondence

* `main.tex` (`arXiv:2112.13563v1`, Section 5):
  - `def:6.1`: `genSpanIter`, `extIter`, `genSpanTwo`, `extTwo`
  - `rem:31`: `genSpan_inter_ball_eq`, `genSpanIter_eq_of_pos`, `genSpanTwo_eq_genSpanIter`
  - `lem:6.1`: `inner_translated_extIter_eq`, `isDaIsometryOn_extIter`, `extIter_self`,
    `extIter_translated_linear`, `extIter_eq_of_pos`, `extTwo_eq_extIter`
  - `lem:3.8`: `genSpanIterSubmodule`, `genSpanIterShiftSubmodule`, `genSpanIter_subset_succ`,
    `genSpanIter_mono_nat`, `genSpanIter_two_eq_closure`, `genSpanTwo_eq_closure`,
    `indexSet_genSpanIter_inter_ball`
  - `rem:new3.1`: `genSpanIter_eq_two_of_two_le`, `genSpanIter_eq_closure_of_two_le`,
    `isClosed_genSpanIter`, `isClosed_genSpanTwo`, `completeSpace_genSpanIterSubmodule`,
    `completeSpace_genSpanTwoSubmodule`, `extIter_eq_two_of_two_le`, `extIter_apply_of_mem_succ`
  - `lem:setahob`: `add_smul_basisVec_mem_genSpanTwo_of_mem_genSpanTwo`,
    `add_smul_basisVec_mem_genSpanTwo`

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2112_13563

variable {a : ℕ → ℝ} {ha : ∀ i, 0 < a i}

/-! ### Section 1: Iterated generalized linear spans and extensions -/

section Definitions

/-- The $n$th-order generalized linear span $\mathrm{GS}^n(E, p)$ of $E \subseteq M_a$ with
respect to $p$ using ball radius $r$. -/
def genSpanIter (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ) :
    ℕ → Set (MaSpace a ha)
  | 0 => E
  | 1 => genSpan E p
  | n + 2 => genSpan (genSpanIter E p r (n + 1) ∩ Metric.ball p r) p

/-- Zero-th step of `genSpanIter`. -/
@[simp]
theorem genSpanIter_zero (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ) :
    genSpanIter E p r 0 = E :=
  rfl

/-- First step of `genSpanIter`. -/
@[simp]
theorem genSpanIter_one (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ) :
    genSpanIter E p r 1 = genSpan E p :=
  rfl

/-- Higher recursive step of `genSpanIter`. -/
@[simp]
theorem genSpanIter_add_two (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ) (n : ℕ) :
    genSpanIter E p r (n + 2) = genSpan (genSpanIter E p r (n + 1) ∩ Metric.ball p r) p :=
  rfl

/-- Recursive step of `genSpanIter` for all `1 ≤ n`. -/
theorem genSpanIter_succ (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    genSpanIter E p r (n + 1) = genSpan (genSpanIter E p r n ∩ Metric.ball p r) p := by
  cases n with
  | zero => omega
  | succ m => exact genSpanIter_add_two E p r m

/-- When `E ⊆ Metric.ball p r`, step `n = 1` of `genSpanIter` also equals the ball-intersected
step from `n = 0`. -/
theorem genSpanIter_one_eq_inter_ball {E : Set (MaSpace a ha)} {p : MaSpace a ha} {r : ℝ}
    (hsub : E ⊆ Metric.ball p r) :
    genSpanIter E p r 1 = genSpan (genSpanIter E p r 0 ∩ Metric.ball p r) p := by
  rw [genSpanIter_one, genSpanIter_zero, Set.inter_eq_left.mpr hsub]

/-- When `E ⊆ Metric.ball p r`, `genSpanIter` satisfies the ball-intersected recurrence for all
`n : ℕ`. -/
theorem genSpanIter_succ_of_subset {E : Set (MaSpace a ha)} {p : MaSpace a ha} {r : ℝ}
    (hsub : E ⊆ Metric.ball p r) (n : ℕ) :
    genSpanIter E p r (n + 1) = genSpan (genSpanIter E p r n ∩ Metric.ball p r) p := by
  cases n with
  | zero => exact genSpanIter_one_eq_inter_ball hsub
  | succ m => exact genSpanIter_add_two E p r m

/-- The $n$th-order iterated extension $F_n$ of $f$ on $\mathrm{GS}^n(E, p)$ using ball radius
$r$. -/
def extIter (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ)
    (f : MaSpace a ha → MaSpace a ha) : ℕ → MaSpace a ha → MaSpace a ha
  | 0 => f
  | 1 => firstOrderExt E p f
  | n + 2 =>
      firstOrderExt (genSpanIter E p r (n + 1) ∩ Metric.ball p r) p (extIter E p r f (n + 1))

/-- Zero-th step of `extIter`. -/
@[simp]
theorem extIter_zero (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ)
    (f : MaSpace a ha → MaSpace a ha) :
    extIter E p r f 0 = f :=
  rfl

/-- First step of `extIter`. -/
@[simp]
theorem extIter_one (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ)
    (f : MaSpace a ha → MaSpace a ha) :
    extIter E p r f 1 = firstOrderExt E p f :=
  rfl

/-- Higher recursive step of `extIter`. -/
@[simp]
theorem extIter_add_two (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ)
    (f : MaSpace a ha → MaSpace a ha) (n : ℕ) :
    extIter E p r f (n + 2) =
      firstOrderExt (genSpanIter E p r (n + 1) ∩ Metric.ball p r) p (extIter E p r f (n + 1)) :=
  rfl

/-- Recursive step of `extIter` for all `1 ≤ n`. -/
theorem extIter_succ (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ)
    (f : MaSpace a ha → MaSpace a ha) {n : ℕ} (hn : 1 ≤ n) :
    extIter E p r f (n + 1) =
      firstOrderExt (genSpanIter E p r n ∩ Metric.ball p r) p (extIter E p r f n) := by
  cases n with
  | zero => omega
  | succ m => exact extIter_add_two E p r f m

/-- When `E ⊆ Metric.ball p r`, `extIter` at step `1` equals `firstOrderExt` on
`genSpanIter E p r 0 ∩ Metric.ball p r`. -/
theorem extIter_one_eq_inter_ball {E : Set (MaSpace a ha)} {p : MaSpace a ha} {r : ℝ}
    (f : MaSpace a ha → MaSpace a ha) (hsub : E ⊆ Metric.ball p r) :
    extIter E p r f 1 =
      firstOrderExt (genSpanIter E p r 0 ∩ Metric.ball p r) p (extIter E p r f 0) := by
  rw [extIter_one, extIter_zero, genSpanIter_zero, Set.inter_eq_left.mpr hsub]

/-- Canonical radius-independent second-order generalized linear span $\mathrm{GS}^2(E, p)$. -/
def genSpanTwo (E : Set (MaSpace a ha)) (p : MaSpace a ha) : Set (MaSpace a ha) :=
  genSpanIter E p 1 2

/-- Unfolding lemma for `genSpanTwo`. -/
theorem genSpanTwo_def (E : Set (MaSpace a ha)) (p : MaSpace a ha) :
    genSpanTwo E p = genSpanIter E p 1 2 :=
  rfl

/-- Canonical radius-independent second-order extension $F_2$ on $\mathrm{GS}^2(E, p)$. -/
def extTwo (E : Set (MaSpace a ha)) (p : MaSpace a ha)
    (f : MaSpace a ha → MaSpace a ha) : MaSpace a ha → MaSpace a ha :=
  extIter E p 1 f 2

/-- Unfolding lemma for `extTwo`. -/
theorem extTwo_def (E : Set (MaSpace a ha)) (p : MaSpace a ha)
    (f : MaSpace a ha → MaSpace a ha) :
    extTwo E p f = extIter E p 1 f 2 :=
  rfl

/-- Base-point membership `p ∈ genSpanIter E p r n` for every `n : ℕ`. -/
theorem mem_genSpanIter_self {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {r : ℝ} (hr : 0 < r) (n : ℕ) : p ∈ genSpanIter E p r n := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    cases n with
    | zero => simpa using mem_genSpan_self hp
    | succ m =>
      rw [genSpanIter_add_two]
      exact mem_genSpan_self ⟨ih, Metric.mem_ball_self hr⟩

private lemma mem_genSpanIter_inter_ball_self {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    p ∈ genSpanIter E p r n ∩ Metric.ball p r :=
  ⟨mem_genSpanIter_self hp hr n, Metric.mem_ball_self hr⟩

private lemma add_half_ball_smul_mem_ball {p v : MaSpace a ha} {r : ℝ} (hr : 0 < r) :
    p + ((r / 2) / (‖v‖ + 1)) • v ∈ Metric.ball p r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
  have hden : 0 < ‖v‖ + 1 := by positivity
  have hμ : 0 ≤ (r / 2) / (‖v‖ + 1) := by positivity
  rw [Real.norm_of_nonneg hμ]
  have hratio : ‖v‖ / (‖v‖ + 1) < 1 := (div_lt_one hden).mpr (by linarith)
  calc ((r / 2) / (‖v‖ + 1)) * ‖v‖ = (r / 2) * (‖v‖ / (‖v‖ + 1)) := by ring
    _ < (r / 2) * 1 := mul_lt_mul_of_pos_left hratio (by positivity)
    _ = r / 2 := mul_one _
    _ < r := by linarith

end Definitions

/-! ### Section 2: Ball-radius independence of iterated spans -/

section RadiusIndependence

private lemma genSpan_inter_ball_subset {S : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ S)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    genSpan (genSpan S p ∩ Metric.ball p t) p ⊆ genSpan (genSpan S p ∩ Metric.ball p s) p := by
  intro u hu
  rw [mem_genSpan_iff] at hu ⊢
  obtain ⟨m, xRep, α, hxRep, hlim⟩ := hu
  let c : ℝ := max 1 (2 * t / s)
  have h2ts_pos : 0 < 2 * t / s := by positivity
  have hc_ge_one : 1 ≤ c := le_max_left 1 _
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge_one
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have htc : t / c < s := by
    have h1 : 2 * t / s ≤ c := le_max_right 1 _
    have h2 : 2 * t ≤ c * s := (div_le_iff₀ hs).mp h1
    have h3 : t < s * c := by linarith
    exact (div_lt_iff₀ hc_pos).mpr h3
  let yRep : Fin (m + 1) → ℕ → MaSpace a ha := fun i j ↦ p + c⁻¹ • (xRep i j - p)
  let β : Fin (m + 1) → ℕ → ℝ := fun i j ↦ c * α i j
  refine ⟨m, yRep, β, ?_, ?_⟩
  · intro i j
    have hx_mem := hxRep i j
    refine ⟨?_, ?_⟩
    · dsimp only [yRep]
      rw [← mem_genSpanSubmodule_iff hp]
      exact (genSpanSubmodule S p hp).smul_mem c⁻¹
        ((mem_genSpan_iff_sub_mem hp (xRep i j)).mp hx_mem.1)
    · dsimp only [yRep]
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      have hdist : ‖xRep i j - p‖ < t := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx_mem.2
      calc c⁻¹ * ‖xRep i j - p‖ < c⁻¹ * t := mul_lt_mul_of_pos_left hdist (inv_pos.mpr hc_pos)
        _ = t / c := inv_mul_eq_div c t
        _ < s := htc
  · have hterm :
        (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, β i j • (yRep i j - p)) =
          fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - p) := by
      funext N
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [yRep, β]
      rw [add_sub_cancel_left, smul_smul, mul_assoc, mul_comm (α i j) c⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hc_ne, one_mul]
    rw [hterm]
    exact hlim

/-- Ball-radius independence for `genSpan (genSpan E p ∩ Metric.ball p r) p`. -/
theorem genSpan_inter_ball_eq {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    genSpan (genSpan E p ∩ Metric.ball p s) p = genSpan (genSpan E p ∩ Metric.ball p t) p :=
  Set.Subset.antisymm (genSpan_inter_ball_subset hp ht hs) (genSpan_inter_ball_subset hp hs ht)

/-- Ball-radius independence of `genSpanIter E p r n` for all `n : ℕ`. -/
theorem genSpanIter_eq_of_pos {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    genSpanIter E p s n = genSpanIter E p t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [genSpanIter_add_two, genSpanIter_add_two]
      have hpS : p ∈ genSpanIter E p s m ∩ Metric.ball p s := by
        cases m with
        | zero => exact ⟨hp, Metric.mem_ball_self hs⟩
        | succ k => exact ⟨mem_genSpanIter_self hp hs (k + 1), Metric.mem_ball_self hs⟩
      cases m with
      | zero =>
        rw [genSpanIter_one]
        exact genSpan_inter_ball_eq hp hs ht
      | succ k =>
        calc genSpan (genSpanIter E p s (k + 2) ∩ Metric.ball p s) p
            = genSpan (genSpan (genSpanIter E p s (k + 1) ∩ Metric.ball p s) p ∩
                Metric.ball p s) p := by rw [genSpanIter_add_two]
          _ = genSpan (genSpan (genSpanIter E p s (k + 1) ∩ Metric.ball p s) p ∩
                Metric.ball p t) p := genSpan_inter_ball_eq hpS hs ht
          _ = genSpan (genSpanIter E p s (k + 2) ∩ Metric.ball p t) p := by
              rw [genSpanIter_add_two]
          _ = genSpan (genSpanIter E p t (k + 2) ∩ Metric.ball p t) p := by rw [ih]

/-- Identification of `genSpanTwo E p` with `genSpanIter E p r 2` for any `r > 0`. -/
theorem genSpanTwo_eq_genSpanIter {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {r : ℝ} (hr : 0 < r) : genSpanTwo E p = genSpanIter E p r 2 := by
  rw [genSpanTwo_def]
  exact genSpanIter_eq_of_pos hp zero_lt_one hr 2

/-- Expression for `genSpanTwo E p` using any ball radius `r > 0`. -/
theorem genSpanTwo_eq_genSpan_inter_ball {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {r : ℝ} (hr : 0 < r) :
    genSpanTwo E p = genSpan (genSpan E p ∩ Metric.ball p r) p := by
  rw [genSpanTwo_eq_genSpanIter hp hr, genSpanIter_add_two, genSpanIter_one]

end RadiusIndependence

/-! ### Section 3: Isometry, inner-product preservation, and linearity for `extIter` -/

section ExtIterProperties

private lemma isDaIsometryOn_inter_ball {S : Set (MaSpace a ha)} {p : MaSpace a ha} {r : ℝ}
    {g : MaSpace a ha → MaSpace a ha} (hg : IsDaIsometryOn S g) :
    IsDaIsometryOn (S ∩ Metric.ball p r) g :=
  (isDaIsometryOn_iff _ _).mpr fun x hx y hy ↦ (isDaIsometryOn_iff _ _).mp hg x hx.1 y hy.1

/-- `extIter E p r f n` is a $d_a$-isometry on `genSpanIter E p r n` for every `n : ℕ`. -/
theorem isDaIsometryOn_extIter {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    IsDaIsometryOn (genSpanIter E p r n) (extIter E p r f n) := by
  induction n with
  | zero =>
    rw [genSpanIter_zero, extIter_zero]
    exact hf
  | succ n ih =>
    cases n with
    | zero =>
      rw [genSpanIter_one, extIter_one]
      exact isDaIsometryOn_firstOrderExt hp hf
    | succ m =>
      rw [genSpanIter_add_two, extIter_add_two]
      exact isDaIsometryOn_firstOrderExt (mem_genSpanIter_inter_ball_self hp hr (m + 1))
        (isDaIsometryOn_inter_ball ih)

/-- Value of `extIter E p r f n` at the base point `p` for every `n : ℕ`. -/
theorem extIter_self {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    extIter E p r f n p = f p := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      rw [extIter_one]
      exact firstOrderExt_self hp hf
    | succ m =>
      rw [extIter_add_two]
      have hfS := isDaIsometryOn_inter_ball (p := p) (r := r)
        (isDaIsometryOn_extIter hp hf hr (m + 1))
      rw [firstOrderExt_self (mem_genSpanIter_inter_ball_self hp hr (m + 1)) hfS, ih]

/-- Inner-product preservation for `T_{-f(p)} ∘ F_n ∘ T_p` on $\mathrm{GS}^n(E, p) - p$ for all
`n : ℕ`. -/
theorem inner_translated_extIter_eq {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r) (n : ℕ)
    {u v : MaSpace a ha} (hu : u ∈ genSpanIter E p r n) (hv : v ∈ genSpanIter E p r n) :
    ⟪(translation (-f p) ∘ extIter E p r f n ∘ translation p) (u - p),
      (translation (-f p) ∘ extIter E p r f n ∘ translation p) (v - p)⟫_ℝ =
      ⟪u - p, v - p⟫_ℝ := by
  cases n with
  | zero =>
    rw [genSpanIter_zero] at hu hv
    rw [extIter_zero]
    exact inner_translatedMap_eq_of_isDaIsometryOn hf hp hu hv
  | succ n =>
    cases n with
    | zero =>
      rw [genSpanIter_one] at hu hv
      rw [extIter_one]
      exact inner_translated_firstOrderExt_eq hp hf hu hv
    | succ m =>
      rw [genSpanIter_add_two] at hu hv
      rw [extIter_add_two]
      have hfS := isDaIsometryOn_inter_ball (p := p) (r := r)
        (isDaIsometryOn_extIter hp hf hr (m + 1))
      have h := inner_translated_firstOrderExt_eq
        (mem_genSpanIter_inter_ball_self hp hr (m + 1)) hfS hu hv
      rwa [extIter_self hp hf hr (m + 1)] at h

/-- Linearity of `T_{-f(p)} ∘ F_n ∘ T_p` on $\mathrm{GS}^n(E, p) - p$ for all `1 ≤ n`. -/
theorem extIter_translated_linear {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) (α β : ℝ) {u v : MaSpace a ha}
    (hu : u ∈ genSpanIter E p r n) (hv : v ∈ genSpanIter E p r n) :
    (translation (-f p) ∘ extIter E p r f n ∘ translation p) (α • (u - p) + β • (v - p)) =
      α • (translation (-f p) ∘ extIter E p r f n ∘ translation p) (u - p) +
        β • (translation (-f p) ∘ extIter E p r f n ∘ translation p) (v - p) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      rw [genSpanIter_one] at hu hv
      rw [extIter_one]
      exact firstOrderExt_translated_linear hp hf α β hu hv
    | succ m =>
      rw [genSpanIter_add_two] at hu hv
      rw [extIter_add_two]
      have hfS := isDaIsometryOn_inter_ball (p := p) (r := r)
        (isDaIsometryOn_extIter hp hf hr (m + 1))
      have h := firstOrderExt_translated_linear
        (mem_genSpanIter_inter_ball_self hp hr (m + 1)) hfS α β hu hv
      rwa [extIter_self hp hf hr (m + 1)] at h

/-- Outside `genSpanIter E p r n`, `extIter E p r f n` vanishes for `1 ≤ n`. -/
theorem extIter_eq_zero_of_notMem {E : Set (MaSpace a ha)} {p : MaSpace a ha} {r : ℝ}
    (f : MaSpace a ha → MaSpace a ha) {n : ℕ} (hn : 1 ≤ n) {u : MaSpace a ha}
    (hu : u ∉ genSpanIter E p r n) : extIter E p r f n u = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      rw [genSpanIter_one] at hu
      rw [extIter_one]
      exact firstOrderExt_eq_zero_of_notMem hu
    | succ m =>
      rw [genSpanIter_add_two] at hu
      rw [extIter_add_two]
      exact firstOrderExt_eq_zero_of_notMem hu

private lemma add_smul_sub_mem_genSpanIter {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) {x : MaSpace a ha}
    (hx : x ∈ genSpanIter E p r n) (c : ℝ) : p + c • (x - p) ∈ genSpanIter E p r n := by
  rcases n with _ | _ | m
  · omega
  · rw [genSpanIter_one] at hx ⊢
    rw [← mem_genSpanSubmodule_iff hp]
    exact (genSpanSubmodule E p hp).smul_mem c ((mem_genSpan_iff_sub_mem hp x).mp hx)
  · rw [genSpanIter_add_two] at hx ⊢
    have hpS := mem_genSpanIter_inter_ball_self hp hr (m + 1)
    rw [← mem_genSpanSubmodule_iff hpS]
    exact (genSpanSubmodule _ p hpS).smul_mem c ((mem_genSpan_iff_sub_mem hpS x).mp hx)

/-- Global ball-radius independence of `extIter E p r f n` for every `n : ℕ`. -/
theorem extIter_eq_of_pos {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    extIter E p s f n = extIter E p t f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      funext u
      let Ss := genSpanIter E p s (m + 1) ∩ Metric.ball p s
      let St := genSpanIter E p t (m + 1) ∩ Metric.ball p t
      let gs := extIter E p s f (m + 1)
      let gt := extIter E p t f (m + 1)
      have hset : genSpan Ss p = genSpan St p := by
        simpa [Ss, St] using genSpanIter_eq_of_pos hp hs ht (m + 2)
      by_cases hu : u ∈ genSpan Ss p
      · have hu' : u ∈ genSpan St p := hset ▸ hu
        have hpSs : p ∈ Ss := mem_genSpanIter_inter_ball_self hp hs (m + 1)
        have hpSt : p ∈ St := mem_genSpanIter_inter_ball_self hp ht (m + 1)
        have hgSs : IsDaIsometryOn Ss gs :=
          isDaIsometryOn_inter_ball (isDaIsometryOn_extIter hp hf hs (m + 1))
        have hgSt : IsDaIsometryOn St gt :=
          isDaIsometryOn_inter_ball (isDaIsometryOn_extIter hp hf ht (m + 1))
        obtain ⟨k, xRep, α, hrep_s⟩ := (mem_genSpan_iff Ss p u).mp hu
        let c : ℝ := max 1 (2 * s / t)
        have h2st_pos : 0 < 2 * s / t := by positivity
        have hc_ge_one : 1 ≤ c := le_max_left 1 _
        have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge_one
        have hc_ne : c ≠ 0 := hc_pos.ne'
        have hst : s / c < t := by
          have h1 : 2 * s / t ≤ c := le_max_right 1 _
          have h2 : 2 * s ≤ c * t := (div_le_iff₀ ht).mp h1
          have h3 : s < t * c := by linarith
          exact (div_lt_iff₀ hc_pos).mpr h3
        let yRep : Fin (k + 1) → ℕ → MaSpace a ha := fun i j ↦ p + c⁻¹ • (xRep i j - p)
        let β : Fin (k + 1) → ℕ → ℝ := fun i j ↦ c * α i j
        have hrep_t : IsGenSpanRep St p k yRep β (u - p) := by
          refine ⟨fun i j ↦ ⟨?_, ?_⟩, ?_⟩
          · have hx_t : xRep i j ∈ genSpanIter E p t (m + 1) := by
              rw [← genSpanIter_eq_of_pos hp hs ht (m + 1)]
              exact (hrep_s.1 i j).1
            exact add_smul_sub_mem_genSpanIter hp ht (by omega) hx_t c⁻¹
          · dsimp only [yRep]
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
            have hdist : ‖xRep i j - p‖ < s := by
              simpa [Metric.mem_ball, dist_eq_norm] using (hrep_s.1 i j).2
            calc c⁻¹ * ‖xRep i j - p‖ < c⁻¹ * s := mul_lt_mul_of_pos_left hdist (inv_pos.mpr hc_pos)
              _ = s / c := inv_mul_eq_div c s
              _ < t := hst
          · have hterm :
                (fun N : ℕ ↦ ∑ i : Fin (k + 1), ∑ j ∈ Finset.range N, β i j • (yRep i j - p)) =
                  fun N : ℕ ↦
                    ∑ i : Fin (k + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - p) := by
              funext N
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp only [yRep, β]
              rw [add_sub_cancel_left, smul_smul, mul_assoc, mul_comm (α i j) c⁻¹, ← mul_assoc,
                mul_inv_cancel₀ hc_ne, one_mul]
            rw [hterm]
            exact hrep_s.2
        have hlim_s := tendsto_firstOrderExt_of_isGenSpanRep hpSs hgSs hrep_s
        have hgs_p : gs p = f p := extIter_self hp hf hs (m + 1)
        have hgt_p : gt p = f p := extIter_self hp hf ht (m + 1)
        have hterm_img :
            (fun N : ℕ ↦ ∑ i : Fin (k + 1), ∑ j ∈ Finset.range N,
                β i j • (translation (-gt p) ∘ gt ∘ translation p) (yRep i j - p)) =
              fun N : ℕ ↦ ∑ i : Fin (k + 1), ∑ j ∈ Finset.range N,
                α i j • (translation (-gs p) ∘ gs ∘ translation p) (xRep i j - p) := by
          funext N
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hx_s : xRep i j ∈ genSpanIter E p s (m + 1) := (hrep_s.1 i j).1
          have hlin := extIter_translated_linear hp hf hs (by omega : 1 ≤ m + 1) c⁻¹ 0
            hx_s (mem_genSpanIter_self hp hs (m + 1))
          have hzero : (0 : ℝ) • (translation (-f p) ∘ gs ∘ translation p) (p - p) = 0 := by
            simp
          have hlin' :
              (translation (-f p) ∘ gs ∘ translation p) (c⁻¹ • (xRep i j - p)) =
                c⁻¹ • (translation (-f p) ∘ gs ∘ translation p) (xRep i j - p) := by
            simpa [zero_smul, add_zero] using hlin
          have hgs_eq_gt : gs = gt := ih
          have hy_sub : yRep i j - p = c⁻¹ • (xRep i j - p) := add_sub_cancel_left p _
          dsimp only [β]
          rw [hy_sub, hgt_p, hgs_p, ← hgs_eq_gt, hlin', smul_smul, mul_assoc,
            mul_comm (α i j) c⁻¹, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
        rw [← hterm_img] at hlim_s
        have heq_t := firstOrderExt_eq_of_tendsto hpSt hgSt hrep_t hlim_s
        have hlhs : (translation (-gs p) ∘ firstOrderExt Ss p gs ∘ translation p) (u - p) =
            firstOrderExt Ss p gs u - gs p := by
          simp only [Function.comp_apply, translation_apply, sub_add_cancel]
          exact (sub_eq_add_neg _ _).symm
        rw [hlhs, hgs_p, hgt_p] at heq_t
        rw [extIter_add_two, extIter_add_two]
        change firstOrderExt Ss p gs u = firstOrderExt St p gt u
        rw [heq_t]
        abel
      · have hu' : u ∉ genSpan St p := hset ▸ hu
        rw [extIter_add_two, extIter_add_two]
        change firstOrderExt Ss p gs u = firstOrderExt St p gt u
        rw [firstOrderExt_eq_zero_of_notMem hu, firstOrderExt_eq_zero_of_notMem hu']

/-- Identification of `extTwo E p f` with `extIter E p r f 2` for any `r > 0`. -/
theorem extTwo_eq_extIter {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r) :
    extTwo E p f = extIter E p r f 2 := by
  rw [extTwo_def]
  exact extIter_eq_of_pos hp hf zero_lt_one hr 2

/-- Inner-product preservation for `T_{-f(p)} ∘ F_2 ∘ T_p` on $\mathrm{GS}^2(E, p) - p$. -/
theorem inner_translated_extTwo_eq {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f)
    {u v : MaSpace a ha} (hu : u ∈ genSpanTwo E p) (hv : v ∈ genSpanTwo E p) :
    ⟪(translation (-f p) ∘ extTwo E p f ∘ translation p) (u - p),
      (translation (-f p) ∘ extTwo E p f ∘ translation p) (v - p)⟫_ℝ = ⟪u - p, v - p⟫_ℝ :=
  inner_translated_extIter_eq hp hf zero_lt_one 2 hu hv

/-- `extTwo E p f` is a $d_a$-isometry on $\mathrm{GS}^2(E, p)$. -/
theorem isDaIsometryOn_extTwo {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    IsDaIsometryOn (genSpanTwo E p) (extTwo E p f) :=
  isDaIsometryOn_extIter hp hf zero_lt_one 2

/-- Value of `extTwo E p f` at `p`. -/
theorem extTwo_self {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    extTwo E p f p = f p :=
  extIter_self hp hf zero_lt_one 2

/-- Linearity of `T_{-f(p)} ∘ F_2 ∘ T_p` on $\mathrm{GS}^2(E, p) - p$. -/
theorem extTwo_translated_linear {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) (α β : ℝ)
    {u v : MaSpace a ha} (hu : u ∈ genSpanTwo E p) (hv : v ∈ genSpanTwo E p) :
    (translation (-f p) ∘ extTwo E p f ∘ translation p) (α • (u - p) + β • (v - p)) =
      α • (translation (-f p) ∘ extTwo E p f ∘ translation p) (u - p) +
        β • (translation (-f p) ∘ extTwo E p f ∘ translation p) (v - p) :=
  extIter_translated_linear hp hf zero_lt_one (by decide : 1 ≤ 2) α β hu hv

/-- Outside `genSpanTwo E p`, `extTwo E p f` defaults to `0`. -/
theorem extTwo_eq_zero_of_notMem {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (f : MaSpace a ha → MaSpace a ha) {u : MaSpace a ha} (hu : u ∉ genSpanTwo E p) :
    extTwo E p f u = 0 :=
  extIter_eq_zero_of_notMem f (by decide : 1 ≤ 2) hu

/-- Continuity of `extIter E p r f n` on `genSpanIter E p r n` for every `n : ℕ`. -/
theorem continuousOn_extIter {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ContinuousOn (extIter E p r f n) (genSpanIter E p r n) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε, hε, fun y hy hxy ↦ ?_⟩
  rw [(isDaIsometryOn_iff _ _).mp (isDaIsometryOn_extIter hp hf hr n) y hy x hx]
  exact hxy

/-- Continuity of `extTwo E p f` on `genSpanTwo E p`. -/
theorem continuousOn_extTwo {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    ContinuousOn (extTwo E p f) (genSpanTwo E p) :=
  continuousOn_extIter hp hf zero_lt_one 2

end ExtIterProperties

/-! ### Section 4: Subspaces, inclusion chain, closure identity, and index sets -/

section SubspacesAndClosure

private lemma add_mem_genSpanIter {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) {v₁ v₂ : MaSpace a ha}
    (hv₁ : p + v₁ ∈ genSpanIter E p r n) (hv₂ : p + v₂ ∈ genSpanIter E p r n) :
    p + (v₁ + v₂) ∈ genSpanIter E p r n := by
  rcases n with _ | _ | m
  · omega
  · rw [genSpanIter_one] at hv₁ hv₂ ⊢
    rw [← mem_genSpanSubmodule_iff hp] at hv₁ hv₂ ⊢
    exact (genSpanSubmodule E p hp).add_mem hv₁ hv₂
  · rw [genSpanIter_add_two] at hv₁ hv₂ ⊢
    have hpS : p ∈ genSpanIter E p r (m + 1) ∩ Metric.ball p r :=
      ⟨mem_genSpanIter_self hp hr (m + 1), Metric.mem_ball_self hr⟩
    rw [← mem_genSpanSubmodule_iff hpS] at hv₁ hv₂ ⊢
    exact (genSpanSubmodule _ p hpS).add_mem hv₁ hv₂

/-- Zero-shifted $n$th-order generalized linear span $\mathrm{GS}^n(E, p) - p$ as a real
`Submodule` for `1 ≤ n`. -/
def genSpanIterSubmodule (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ)
    (hp : p ∈ E) (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) : Submodule ℝ (MaSpace a ha) where
  carrier := {v | p + v ∈ genSpanIter E p r n}
  zero_mem' := by simpa using mem_genSpanIter_self hp hr n
  add_mem' {v₁ v₂} hv₁ hv₂ := by
    simp only [Set.mem_ofPred_eq] at hv₁ hv₂ ⊢
    exact add_mem_genSpanIter hp hr hn hv₁ hv₂
  smul_mem' c {v} hv := by
    simp only [Set.mem_ofPred_eq] at hv ⊢
    have hsmul := add_smul_sub_mem_genSpanIter hp hr hn hv c
    simpa [add_sub_cancel_left] using hsmul

/-- Membership characterization for `genSpanIterSubmodule`. -/
@[simp]
theorem mem_genSpanIterSubmodule_iff (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ)
    (hp : p ∈ E) (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) (v : MaSpace a ha) :
    v ∈ genSpanIterSubmodule E p r hp hr hn ↔ p + v ∈ genSpanIter E p r n :=
  Iff.rfl

/-- Equivalently, `u ∈ genSpanIter E p r n` iff `u - p ∈ genSpanIterSubmodule E p r hp hr hn`. -/
theorem mem_genSpanIter_iff_sub_mem (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ)
    (hp : p ∈ E) (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) (u : MaSpace a ha) :
    u ∈ genSpanIter E p r n ↔ u - p ∈ genSpanIterSubmodule E p r hp hr hn := by
  simp [mem_genSpanIterSubmodule_iff]

/-- Shifted by any `p' ∈ genSpanIter E p r n`, `genSpanIter E p r n - p'` is a real `Submodule`
for `1 ≤ n`. -/
def genSpanIterShiftSubmodule (E : Set (MaSpace a ha)) (p p' : MaSpace a ha) (r : ℝ)
    (hp : p ∈ E) (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) (hp' : p' ∈ genSpanIter E p r n) :
    Submodule ℝ (MaSpace a ha) where
  carrier := {v | p' + v ∈ genSpanIter E p r n}
  zero_mem' := by simpa using hp'
  add_mem' {v₁ v₂} hv₁ hv₂ := by
    simp only [Set.mem_ofPred_eq] at hv₁ hv₂ ⊢
    rw [mem_genSpanIter_iff_sub_mem E p r hp hr hn] at hv₁ hv₂ ⊢
    have hp'_sub : p' - p ∈ genSpanIterSubmodule E p r hp hr hn :=
      (mem_genSpanIter_iff_sub_mem E p r hp hr hn p').mp hp'
    have hEq : (p' + (v₁ + v₂)) - p = ((p' + v₁) - p) + ((p' + v₂) - p) - (p' - p) := by abel
    rw [hEq]
    exact (genSpanIterSubmodule E p r hp hr hn).sub_mem
      ((genSpanIterSubmodule E p r hp hr hn).add_mem hv₁ hv₂) hp'_sub
  smul_mem' c {v} hv := by
    simp only [Set.mem_ofPred_eq] at hv ⊢
    rw [mem_genSpanIter_iff_sub_mem E p r hp hr hn] at hv ⊢
    have hp'_sub : p' - p ∈ genSpanIterSubmodule E p r hp hr hn :=
      (mem_genSpanIter_iff_sub_mem E p r hp hr hn p').mp hp'
    have hEq : (p' + c • v) - p = c • ((p' + v) - p) + (1 - c) • (p' - p) := by
      simp only [sub_smul, one_smul, smul_sub, smul_add]
      abel
    rw [hEq]
    exact (genSpanIterSubmodule E p r hp hr hn).add_mem
      ((genSpanIterSubmodule E p r hp hr hn).smul_mem c hv)
      ((genSpanIterSubmodule E p r hp hr hn).smul_mem (1 - c) hp'_sub)

/-- Membership characterization for `genSpanIterShiftSubmodule`. -/
@[simp]
theorem mem_genSpanIterShiftSubmodule_iff (E : Set (MaSpace a ha)) (p p' : MaSpace a ha) (r : ℝ)
    (hp : p ∈ E) (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) (hp' : p' ∈ genSpanIter E p r n)
    (v : MaSpace a ha) :
    v ∈ genSpanIterShiftSubmodule E p p' r hp hr hn hp' ↔ p' + v ∈ genSpanIter E p r n :=
  Iff.rfl

/-- Zero-shifted second-order generalized linear span $\mathrm{GS}^2(E, p) - p$ as a real
`Submodule`. -/
def genSpanTwoSubmodule (E : Set (MaSpace a ha)) (p : MaSpace a ha) (hp : p ∈ E) :
    Submodule ℝ (MaSpace a ha) where
  carrier := {v | p + v ∈ genSpanTwo E p}
  zero_mem' := (genSpanIterSubmodule E p 1 hp zero_lt_one (by decide : 1 ≤ 2)).zero_mem'
  add_mem' := (genSpanIterSubmodule E p 1 hp zero_lt_one (by decide : 1 ≤ 2)).add_mem'
  smul_mem' := (genSpanIterSubmodule E p 1 hp zero_lt_one (by decide : 1 ≤ 2)).smul_mem'

/-- Membership characterization for `genSpanTwoSubmodule`. -/
theorem mem_genSpanTwoSubmodule_iff (E : Set (MaSpace a ha)) (p : MaSpace a ha) (hp : p ∈ E)
    (v : MaSpace a ha) :
    v ∈ genSpanTwoSubmodule E p hp ↔ p + v ∈ genSpanTwo E p :=
  Iff.rfl

/-- Equivalently, `u ∈ genSpanTwo E p` iff `u - p ∈ genSpanTwoSubmodule E p hp`. -/
theorem mem_genSpanTwo_iff_sub_mem (E : Set (MaSpace a ha)) (p : MaSpace a ha) (hp : p ∈ E)
    (u : MaSpace a ha) :
    u ∈ genSpanTwo E p ↔ u - p ∈ genSpanTwoSubmodule E p hp := by
  rw [mem_genSpanTwoSubmodule_iff, add_sub_cancel]

/-- Shifted by `p' ∈ genSpanTwo E p`, `genSpanTwo E p - p'` is a real `Submodule`. -/
def genSpanTwoShiftSubmodule (E : Set (MaSpace a ha)) (p p' : MaSpace a ha) (hp : p ∈ E)
    (hp' : p' ∈ genSpanTwo E p) : Submodule ℝ (MaSpace a ha) where
  carrier := {v | p' + v ∈ genSpanTwo E p}
  zero_mem' :=
    (genSpanIterShiftSubmodule E p p' 1 hp zero_lt_one (by decide : 1 ≤ 2) hp').zero_mem'
  add_mem' :=
    (genSpanIterShiftSubmodule E p p' 1 hp zero_lt_one (by decide : 1 ≤ 2) hp').add_mem'
  smul_mem' :=
    (genSpanIterShiftSubmodule E p p' 1 hp zero_lt_one (by decide : 1 ≤ 2) hp').smul_mem'

/-- Membership characterization for `genSpanTwoShiftSubmodule`. -/
theorem mem_genSpanTwoShiftSubmodule_iff (E : Set (MaSpace a ha)) (p p' : MaSpace a ha)
    (hp : p ∈ E) (hp' : p' ∈ genSpanTwo E p) (v : MaSpace a ha) :
    v ∈ genSpanTwoShiftSubmodule E p p' hp hp' ↔ p' + v ∈ genSpanTwo E p :=
  Iff.rfl

/-- Additivity of `T_{-f(p)} ∘ F_n ∘ T_p` on `genSpanIterSubmodule` for `1 ≤ n`. -/
theorem extIter_translated_add {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) {x y : MaSpace a ha}
    (hx : x ∈ genSpanIterSubmodule E p r hp hr hn)
    (hy : y ∈ genSpanIterSubmodule E p r hp hr hn) :
    (translation (-f p) ∘ extIter E p r f n ∘ translation p) (x + y) =
      (translation (-f p) ∘ extIter E p r f n ∘ translation p) x +
        (translation (-f p) ∘ extIter E p r f n ∘ translation p) y := by
  have hx' : p + x ∈ genSpanIter E p r n := (mem_genSpanIterSubmodule_iff _ _ _ hp hr hn x).mp hx
  have hy' : p + y ∈ genSpanIter E p r n := (mem_genSpanIterSubmodule_iff _ _ _ hp hr hn y).mp hy
  have h := extIter_translated_linear hp hf hr hn 1 1 hx' hy'
  simpa [add_sub_cancel_left] using h

/-- Scalar homogeneity of `T_{-f(p)} ∘ F_n ∘ T_p` on `genSpanIterSubmodule` for `1 ≤ n`. -/
theorem extIter_translated_smul {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) (c : ℝ) {x : MaSpace a ha}
    (hx : x ∈ genSpanIterSubmodule E p r hp hr hn) :
    (translation (-f p) ∘ extIter E p r f n ∘ translation p) (c • x) =
      c • (translation (-f p) ∘ extIter E p r f n ∘ translation p) x := by
  have hx' : p + x ∈ genSpanIter E p r n := (mem_genSpanIterSubmodule_iff _ _ _ hp hr hn x).mp hx
  have h := extIter_translated_linear hp hf hr hn c 0 hx' (mem_genSpanIter_self hp hr n)
  simpa [add_sub_cancel_left] using h

private lemma translated_extIter_apply (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ)
    (f : MaSpace a ha → MaSpace a ha) (n : ℕ) (x : MaSpace a ha) :
    (translation (-f p) ∘ extIter E p r f n ∘ translation p) x =
      extIter E p r f n (p + x) - f p := by
  simp only [Function.comp_apply, translation_apply]
  rw [add_comm x p, sub_eq_add_neg]

/-- The shifted $n$th-order extension as a bundled `LinearIsometry` on `genSpanIterSubmodule` for
`1 ≤ n`. -/
def extIterLinearIsometry (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ)
    (hp : p ∈ E) (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n)
    (f : MaSpace a ha → MaSpace a ha) (hf : IsDaIsometryOn E f) :
    genSpanIterSubmodule E p r hp hr hn →ₗᵢ[ℝ] MaSpace a ha where
  toFun x := extIter E p r f n (p + x.1) - f p
  map_add' x y := by
    rw [Submodule.coe_add, ← translated_extIter_apply, ← translated_extIter_apply,
      ← translated_extIter_apply]
    exact extIter_translated_add hp hf hr hn x.2 y.2
  map_smul' c x := by
    rw [Submodule.coe_smul, RingHom.id_apply, ← translated_extIter_apply,
      ← translated_extIter_apply]
    exact extIter_translated_smul hp hf hr hn c x.2
  norm_map' x := by
    have hx : p + x.1 ∈ genSpanIter E p r n :=
      (mem_genSpanIterSubmodule_iff _ _ _ hp hr hn x.1).mp x.2
    have hdist := (isDaIsometryOn_iff _ _).mp (isDaIsometryOn_extIter hp hf hr n)
      (p + x.1) hx p (mem_genSpanIter_self hp hr n)
    rw [extIter_self hp hf hr n, dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hdist
    exact hdist

/-- Evaluation of `extIterLinearIsometry`. -/
theorem extIterLinearIsometry_apply (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ)
    (hp : p ∈ E) (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n)
    (f : MaSpace a ha → MaSpace a ha) (hf : IsDaIsometryOn E f)
    (x : genSpanIterSubmodule E p r hp hr hn) :
    extIterLinearIsometry E p r hp hr hn f hf x = extIter E p r f n (p + x.1) - f p :=
  rfl

/-- Inclusion `genSpanIter E p r n ⊆ genSpanIter E p r (n + 1)` for every `n : ℕ`. -/
theorem genSpanIter_subset_succ {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    genSpanIter E p r n ⊆ genSpanIter E p r (n + 1) := by
  cases n with
  | zero =>
    rw [genSpanIter_zero, genSpanIter_one]
    exact subset_genSpan hp
  | succ m =>
    intro x hx
    let μ : ℝ := (r / 2) / (‖x - p‖ + 1)
    have hμ_pos : 0 < μ := by positivity
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    let v : MaSpace a ha := p + μ • (x - p)
    have hv_mem : v ∈ genSpanIter E p r (m + 1) :=
      add_smul_sub_mem_genSpanIter hp hr (by omega) hx μ
    have hv_ball : v ∈ Metric.ball p r := add_half_ball_smul_mem_ball hr
    have hv_next : v ∈ genSpanIter E p r (m + 2) := by
      rw [genSpanIter_add_two]
      exact subset_genSpan (mem_genSpanIter_inter_ball_self hp hr (m + 1)) ⟨hv_mem, hv_ball⟩
    have hx_eq : x = p + μ⁻¹ • (v - p) := by
      dsimp only [v]
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
      abel
    rw [hx_eq]
    exact add_smul_sub_mem_genSpanIter hp hr (by omega : 1 ≤ m + 2) hv_next μ⁻¹

/-- Monotonicity of `genSpanIter E p r n` in the order `n : ℕ`. -/
theorem genSpanIter_mono_nat {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {r : ℝ} (hr : 0 < r) {m n : ℕ} (hmn : m ≤ n) :
    genSpanIter E p r m ⊆ genSpanIter E p r n := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih (genSpanIter_subset_succ hp hr _)

/-- Base-point membership `p ∈ genSpanTwo E p`. -/
theorem mem_genSpanTwo_self {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E) :
    p ∈ genSpanTwo E p :=
  mem_genSpanIter_self hp zero_lt_one 2

/-- Inclusion `E ⊆ genSpanTwo E p`. -/
theorem subset_genSpanTwo {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E) :
    E ⊆ genSpanTwo E p := by
  rw [genSpanTwo_def, ← genSpanIter_zero E p 1]
  exact genSpanIter_mono_nat hp zero_lt_one (Nat.zero_le 2)

/-- Inclusion `genSpan E p ⊆ genSpanTwo E p`. -/
theorem genSpan_subset_genSpanTwo {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E) :
    genSpan E p ⊆ genSpanTwo E p := by
  rw [genSpanTwo_def, ← genSpanIter_one E p 1]
  exact genSpanIter_mono_nat hp zero_lt_one (by decide : 1 ≤ 2)

/-- Identification of the second-order span with the topological closure of the first-order span:
$\mathrm{GS}^2(E, p) = \overline{\mathrm{GS}(E, p)}$. -/
theorem genSpanIter_two_eq_closure {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {r : ℝ} (hr : 0 < r) : genSpanIter E p r 2 = closure (genSpan E p) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    rw [genSpanIter_add_two, genSpanIter_one, mem_genSpan_iff] at hy
    obtain ⟨m, vRep, α, hvRep, hlim⟩ := hy
    let ySeq : ℕ → MaSpace a ha :=
      fun N ↦ p + ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (vRep i j - p)
    have hySeq_mem : ∀ N : ℕ, ySeq N ∈ genSpan E p := by
      intro N
      dsimp only [ySeq]
      rw [← mem_genSpanSubmodule_iff hp]
      refine (genSpanSubmodule E p hp).sum_mem fun i _ ↦
        (genSpanSubmodule E p hp).sum_mem fun j _ ↦ ?_
      exact (genSpanSubmodule E p hp).smul_mem (α i j)
        ((mem_genSpan_iff_sub_mem hp (vRep i j)).mp (hvRep i j).1)
    have hySeq_lim : Tendsto ySeq atTop (nhds y) := by
      have h := hlim.const_add p
      have heq : p + (y - p) = y := by abel
      rwa [heq] at h
    exact mem_closure_of_tendsto hySeq_lim (Eventually.of_forall hySeq_mem)
  · intro x hx
    obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp hx
    let y : ℕ → MaSpace a ha := fun j ↦
      match j with
      | 0 => s 0 - p
      | k + 1 => s (k + 1) - s k
    have hy_sum : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), y j = s k - p := by
      intro k
      induction k with
      | zero => simp [y]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [y]
        abel
    have hy_lim : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, y j) atTop (nhds (x - p)) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      have hterm : (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), y j) = fun k : ℕ ↦ s k - p := by
        funext k
        exact hy_sum k
      rw [hterm]
      exact hs_lim.sub_const p
    have hy_mem : ∀ j : ℕ, y j ∈ genSpanSubmodule E p hp := by
      intro j
      cases j with
      | zero => exact (mem_genSpan_iff_sub_mem hp (s 0)).mp (hs_mem 0)
      | succ k =>
        dsimp only [y]
        have hEq : s (k + 1) - s k = (s (k + 1) - p) - (s k - p) := by abel
        rw [hEq]
        exact (genSpanSubmodule E p hp).sub_mem
          ((mem_genSpan_iff_sub_mem hp (s (k + 1))).mp (hs_mem (k + 1)))
          ((mem_genSpan_iff_sub_mem hp (s k)).mp (hs_mem k))
    let μ : ℕ → ℝ := fun j ↦ (r / 2) / (‖y j‖ + 1)
    have hμ_pos : ∀ j : ℕ, 0 < μ j := fun j ↦ by dsimp only [μ]; positivity
    let v : ℕ → MaSpace a ha := fun j ↦ p + μ j • y j
    let α : ℕ → ℝ := fun j ↦ (μ j)⁻¹
    rw [genSpanIter_add_two, genSpanIter_one, mem_genSpan_iff]
    refine ⟨0, fun _ j ↦ v j, fun _ j ↦ α j, ?_, ?_⟩
    · intro _ j
      refine ⟨?_, ?_⟩
      · dsimp only [v]
        rw [← mem_genSpanSubmodule_iff hp]
        exact (genSpanSubmodule E p hp).smul_mem (μ j) (hy_mem j)
      · dsimp only [v]
        exact add_half_ball_smul_mem_ball hr
    · have hterm :
          (fun N : ℕ ↦ ∑ _ : Fin 1, ∑ j ∈ Finset.range N, α j • (v j - p)) =
            fun N : ℕ ↦ ∑ j ∈ Finset.range N, y j := by
        funext N
        rw [Fin.sum_univ_one]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [v, α]
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hμ_pos j).ne', one_smul]
      rw [hterm]
      exact hy_lim

/-- Canonical radius-free closure identity $\mathrm{GS}^2(E, p) = \overline{\mathrm{GS}(E, p)}$. -/
theorem genSpanTwo_eq_closure {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E) :
    genSpanTwo E p = closure (genSpan E p) := by
  rw [genSpanTwo_def]
  exact genSpanIter_two_eq_closure hp zero_lt_one

/-- Index-set invariance under open-ball intersection:
$\Lambda(\mathrm{GS}^n(E, p)) = \Lambda(\mathrm{GS}^n(E, p) \cap B_r(p))$ for `1 ≤ n`. -/
theorem indexSet_genSpanIter_inter_ball {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) :
    indexSet (genSpanIter E p r n) = indexSet (genSpanIter E p r n ∩ Metric.ball p r) := by
  refine Set.Subset.antisymm ?_ (indexSet_mono Set.inter_subset_left)
  intro i hi
  rw [mem_indexSet_iff] at hi ⊢
  obtain ⟨x, hx, α, hα, hx'⟩ := hi
  let S := genSpanIterSubmodule E p r hp hr hn
  have hdiff : α • basisVec a ha i ∈ S := by
    have h1 : x - p ∈ S := (mem_genSpanIter_iff_sub_mem E p r hp hr hn x).mp hx
    have h2 : (x + α • basisVec a ha i) - p ∈ S :=
      (mem_genSpanIter_iff_sub_mem E p r hp hr hn _).mp hx'
    have hEq : α • basisVec a ha i = ((x + α • basisVec a ha i) - p) - (x - p) := by abel
    rw [hEq]
    exact S.sub_mem h2 h1
  have hbasis : basisVec a ha i ∈ S := by
    simpa [smul_smul, inv_mul_cancel₀ hα, one_smul] using S.smul_mem α⁻¹ hdiff
  let μ : ℝ := (r / 2) / (a i + 1)
  have hai : 0 < a i := ha i
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  refine ⟨p, ⟨mem_genSpanIter_self hp hr n, Metric.mem_ball_self hr⟩, μ, hμ_pos.ne', ?_, ?_⟩
  · exact (mem_genSpanIterSubmodule_iff E p r hp hr hn _).mp (S.smul_mem μ hbasis)
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hμ_pos.le, norm_basisVec]
    have hden : 0 < a i + 1 := by positivity
    have hratio : a i / (a i + 1) < 1 := (div_lt_one hden).mpr (by linarith)
    calc μ * a i = (r / 2) * (a i / (a i + 1)) := by dsimp only [μ]; ring
      _ < (r / 2) * 1 := mul_lt_mul_of_pos_left hratio (by positivity)
      _ = r / 2 := mul_one _
      _ < r := by linarith

/-- Index-set invariance for `genSpanTwo E p`. -/
theorem indexSet_genSpanTwo_inter_ball {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {r : ℝ} (hr : 0 < r) :
    indexSet (genSpanTwo E p) = indexSet (genSpanTwo E p ∩ Metric.ball p r) := by
  rw [genSpanTwo_eq_genSpanIter hp hr]
  exact indexSet_genSpanIter_inter_ball hp hr (by decide : 1 ≤ 2)

/-- For `n = 0`, `E ⊆ Metric.ball p r` directly gives
`indexSet E = indexSet (E ∩ Metric.ball p r)`. -/
theorem indexSet_eq_inter_ball_of_subset {E : Set (MaSpace a ha)} {p : MaSpace a ha} {r : ℝ}
    (hsub : E ⊆ Metric.ball p r) : indexSet E = indexSet (E ∩ Metric.ball p r) := by
  rw [Set.inter_eq_left.mpr hsub]

end SubspacesAndClosure

/-! ### Section 5: Stabilization at $n \ge 2$, completeness, and compatibility -/

section StabilizationAndCompleteness

/-- Stabilization of the generalized linear span at order $2$:
$\mathrm{GS}^n(E, p) = \mathrm{GS}^2(E, p)$ for all `2 ≤ n`. -/
theorem genSpanIter_eq_two_of_two_le {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    genSpanIter E p r n = genSpanIter E p r 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h2 | hgt
    · have : n + 1 = 2 := h2.symm
      rw [this]
    · have hn2 : 2 ≤ n := by omega
      have ihn := ih hn2
      refine Set.Subset.antisymm ?_ ?_
      · intro x hx
        rw [genSpanIter_succ E p r (by omega : 1 ≤ n), mem_genSpan_iff] at hx
        obtain ⟨m, uRep, α, huRep, hlim⟩ := hx
        let xSeq : ℕ → MaSpace a ha :=
          fun N ↦ p + ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (uRep i j - p)
        have hxSeq_mem : ∀ N : ℕ, xSeq N ∈ genSpanIter E p r 2 := by
          intro N
          rw [← ihn]
          dsimp only [xSeq]
          rw [← mem_genSpanIterSubmodule_iff E p r hp hr (by omega : 1 ≤ n)]
          refine (genSpanIterSubmodule E p r hp hr (by omega : 1 ≤ n)).sum_mem fun i _ ↦
            (genSpanIterSubmodule E p r hp hr (by omega : 1 ≤ n)).sum_mem fun j _ ↦ ?_
          exact (genSpanIterSubmodule E p r hp hr (by omega : 1 ≤ n)).smul_mem (α i j)
            ((mem_genSpanIter_iff_sub_mem E p r hp hr (by omega : 1 ≤ n) _).mp (huRep i j).1)
        have hxSeq_lim : Tendsto xSeq atTop (nhds x) := by
          have h := hlim.const_add p
          have heq : p + (x - p) = x := by abel
          rwa [heq] at h
        have hclosed : IsClosed (genSpanIter E p r 2) := by
          rw [genSpanIter_two_eq_closure hp hr]
          exact isClosed_closure
        exact hclosed.mem_of_tendsto hxSeq_lim (Eventually.of_forall hxSeq_mem)
      · rw [← ihn]
        exact genSpanIter_subset_succ hp hr n

/-- Stabilization to closure for all `2 ≤ n`:
$\mathrm{GS}^n(E, p) = \overline{\mathrm{GS}(E, p)}$. -/
theorem genSpanIter_eq_closure_of_two_le {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    genSpanIter E p r n = closure (genSpan E p) := by
  rw [genSpanIter_eq_two_of_two_le hp hr hn, genSpanIter_two_eq_closure hp hr]

/-- Closedness of `genSpanIter E p r n` in `MaSpace a ha` for all `2 ≤ n`. -/
theorem isClosed_genSpanIter {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    IsClosed (genSpanIter E p r n) := by
  rw [genSpanIter_eq_closure_of_two_le hp hr hn]
  exact isClosed_closure

/-- Closedness of `genSpanTwo E p` in `MaSpace a ha`. -/
theorem isClosed_genSpanTwo {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E) :
    IsClosed (genSpanTwo E p) := by
  rw [genSpanTwo_eq_closure hp]
  exact isClosed_closure

/-- Completeness of the shifted Hilbert subspace `genSpanIterSubmodule` for all `2 ≤ n`. -/
theorem completeSpace_genSpanIterSubmodule {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    CompleteSpace (genSpanIterSubmodule E p r hp hr (Nat.le_of_succ_le hn)) := by
  have hclosed :
      IsClosed (genSpanIterSubmodule E p r hp hr (Nat.le_of_succ_le hn) :
        Set (MaSpace a ha)) := by
    have hset :
        (genSpanIterSubmodule E p r hp hr (Nat.le_of_succ_le hn) : Set (MaSpace a ha)) =
          (fun v : MaSpace a ha ↦ p + v) ⁻¹' genSpanIter E p r n := by
      ext v
      simp [mem_genSpanIterSubmodule_iff]
    rw [hset]
    exact (isClosed_genSpanIter hp hr hn).preimage (continuous_const.add continuous_id)
  exact hclosed.completeSpace_coe

/-- Completeness of the shifted second-order Hilbert subspace `genSpanTwoSubmodule`. -/
theorem completeSpace_genSpanTwoSubmodule {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) : CompleteSpace (genSpanTwoSubmodule E p hp) := by
  have hclosed : IsClosed (genSpanTwoSubmodule E p hp : Set (MaSpace a ha)) := by
    have hset : (genSpanTwoSubmodule E p hp : Set (MaSpace a ha)) =
        (fun v : MaSpace a ha ↦ p + v) ⁻¹' genSpanTwo E p := by
      ext v
      simp [mem_genSpanTwoSubmodule_iff]
    rw [hset]
    exact (isClosed_genSpanTwo hp).preimage (continuous_const.add continuous_id)
  exact hclosed.completeSpace_coe

/-- One-step compatibility: `extIter E p r f (n + 1)` extends `extIter E p r f n` on
`genSpanIter E p r n` for every `n : ℕ`. -/
theorem extIter_apply_of_mem_succ {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r)
    (n : ℕ) {u : MaSpace a ha} (hu : u ∈ genSpanIter E p r n) :
    extIter E p r f (n + 1) u = extIter E p r f n u := by
  cases n with
  | zero =>
    rw [genSpanIter_zero] at hu
    rw [extIter_one, extIter_zero]
    exact firstOrderExt_apply_of_mem hp hf hu
  | succ m =>
    let μ : ℝ := (r / 2) / (‖u - p‖ + 1)
    have hμ_pos : 0 < μ := by positivity
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    let v : MaSpace a ha := p + μ • (u - p)
    have hv_mem : v ∈ genSpanIter E p r (m + 1) :=
      add_smul_sub_mem_genSpanIter hp hr (by omega) hu μ
    have hv_ball : v ∈ Metric.ball p r := add_half_ball_smul_mem_ball hr
    have hpS : p ∈ genSpanIter E p r (m + 1) ∩ Metric.ball p r :=
      mem_genSpanIter_inter_ball_self hp hr (m + 1)
    have hfS :
        IsDaIsometryOn (genSpanIter E p r (m + 1) ∩ Metric.ball p r)
          (extIter E p r f (m + 1)) :=
      isDaIsometryOn_inter_ball (isDaIsometryOn_extIter hp hf hr (m + 1))
    have hv_eq : extIter E p r f (m + 2) v = extIter E p r f (m + 1) v := by
      rw [extIter_add_two]
      exact firstOrderExt_apply_of_mem hpS hfS ⟨hv_mem, hv_ball⟩
    have hlin_next := extIter_translated_linear hp hf hr (by omega : 1 ≤ m + 2) μ 0
      (genSpanIter_subset_succ hp hr (m + 1) hu) (mem_genSpanIter_self hp hr (m + 2))
    have hlin_cur := extIter_translated_linear hp hf hr (by omega : 1 ≤ m + 1) μ 0
      hu (mem_genSpanIter_self hp hr (m + 1))
    have hv_sub : μ • (u - p) + (0 : ℝ) • (p - p) = v - p := by
      dsimp only [v]
      simp [add_sub_cancel_left]
    rw [hv_sub] at hlin_next hlin_cur
    have htrans_eq :
        (translation (-f p) ∘ extIter E p r f (m + 2) ∘ translation p) (v - p) =
          (translation (-f p) ∘ extIter E p r f (m + 1) ∘ translation p) (v - p) := by
      simp only [Function.comp_apply, translation_apply, sub_add_cancel, hv_eq]
    rw [htrans_eq, hlin_cur] at hlin_next
    have hsmul :
        μ • (translation (-f p) ∘ extIter E p r f (m + 2) ∘ translation p) (u - p) =
          μ • (translation (-f p) ∘ extIter E p r f (m + 1) ∘ translation p) (u - p) := by
      simpa [zero_smul, add_zero] using hlin_next.symm
    have hcancel := smul_right_injective (MaSpace a ha) hμ_ne hsmul
    simp only [Function.comp_apply, translation_apply, sub_add_cancel] at hcancel
    have hcancel' : extIter E p r f (m + 2) u - f p = extIter E p r f (m + 1) u - f p := by
      simpa [sub_eq_add_neg] using hcancel
    exact sub_left_inj.mp hcancel'

/-- Compatibility across orders `m ≤ n`: `extIter E p r f n` agrees with `extIter E p r f m` on
`genSpanIter E p r m`. -/
theorem extIter_eqOn_of_le {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r)
    {m n : ℕ} (hmn : m ≤ n) :
    Set.EqOn (extIter E p r f n) (extIter E p r f m) (genSpanIter E p r m) := by
  induction hmn with
  | refl => exact Set.eqOn_refl _ _
  | @step k hmk ih =>
    intro x hx
    rw [extIter_apply_of_mem_succ hp hf hr k (genSpanIter_mono_nat hp hr hmk hx)]
    exact ih hx

/-- On `E`, `extIter E p r f n` agrees with `f` for every `n : ℕ`. -/
theorem extIter_apply_of_mem {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r) (n : ℕ)
    {x : MaSpace a ha} (hx : x ∈ E) : extIter E p r f n x = f x := by
  have h := extIter_eqOn_of_le hp hf hr (Nat.zero_le n) hx
  simpa using h

/-- `extIter E p r f n` extends `f` on `E` for every `n : ℕ`. -/
theorem extIter_eq_of_mem {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Set.EqOn (extIter E p r f n) f E :=
  fun _ hx ↦ extIter_apply_of_mem hp hf hr n hx

/-- Stabilization of the iterated extension at order $2$:
`extIter E p r f n = extIter E p r f 2` for all `2 ≤ n`. -/
theorem extIter_eq_two_of_two_le {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 2 ≤ n) :
    extIter E p r f n = extIter E p r f 2 := by
  funext u
  by_cases hu : u ∈ genSpanIter E p r 2
  · exact extIter_eqOn_of_le hp hf hr hn hu
  · have hu' : u ∉ genSpanIter E p r n := by
      rwa [genSpanIter_eq_two_of_two_le hp hr hn]
    rw [extIter_eq_zero_of_notMem f (by omega : 1 ≤ n) hu',
      extIter_eq_zero_of_notMem f (by decide : 1 ≤ 2) hu]

/-- On `E`, `extTwo E p f` agrees with `f`. -/
theorem extTwo_apply_of_mem {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {x : MaSpace a ha} (hx : x ∈ E) :
    extTwo E p f x = f x :=
  extIter_apply_of_mem hp hf zero_lt_one 2 hx

/-- `extTwo E p f` extends `f` on `E`. -/
theorem extTwo_eq_of_mem {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    Set.EqOn (extTwo E p f) f E :=
  extIter_eq_of_mem hp hf zero_lt_one 2

/-- On `genSpan E p`, `extTwo E p f` agrees with `firstOrderExt E p f`. -/
theorem extTwo_apply_of_mem_genSpan {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {u : MaSpace a ha}
    (hu : u ∈ genSpan E p) : extTwo E p f u = firstOrderExt E p f u := by
  have h := extIter_eqOn_of_le hp hf zero_lt_one (by decide : 1 ≤ 2) hu
  simpa [extTwo_def] using h

/-- `extTwo E p f` extends `firstOrderExt E p f` on `genSpan E p`. -/
theorem extTwo_eq_firstOrderExt_of_mem {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    Set.EqOn (extTwo E p f) (firstOrderExt E p f) (genSpan E p) :=
  fun _ hu ↦ extTwo_apply_of_mem_genSpan hp hf hu

end StabilizationAndCompleteness

/-! ### Section 6: Coordinate-line containment in $\mathrm{GS}^2(E, p)$ -/

section CoordinateLines

/-- If $i \in \Lambda(\mathrm{GS}^2(E, p))$ and $p' \in \mathrm{GS}^2(E, p)$, then the entire line
$p' + \alpha e_i$ lies in $\mathrm{GS}^2(E, p)$ for every $\alpha \in \mathbb{R}$. -/
theorem add_smul_basisVec_mem_genSpanTwo_of_mem_genSpanTwo {E : Set (MaSpace a ha)}
    {p p' : MaSpace a ha} (hp : p ∈ E) {i : ℕ} (hi : i ∈ indexSet (genSpanTwo E p))
    (hp' : p' ∈ genSpanTwo E p) (α : ℝ) :
    p' + α • basisVec a ha i ∈ genSpanTwo E p := by
  have hi' : i ∈ indexSet (genSpanTwo E p ∩ Metric.ball p 1) := by
    rwa [← indexSet_genSpanTwo_inter_ball hp zero_lt_one]
  have hpS : p ∈ genSpanTwo E p ∩ Metric.ball p 1 :=
    ⟨mem_genSpanTwo_self hp, Metric.mem_ball_self zero_lt_one⟩
  have hline : p + α • basisVec a ha i ∈ genSpan (genSpanTwo E p ∩ Metric.ball p 1) p :=
    add_smul_basisVec_mem_genSpan hpS hi' α
  have hthree : genSpan (genSpanTwo E p ∩ Metric.ball p 1) p = genSpanTwo E p := by
    rw [genSpanTwo_def]
    simpa [genSpanIter_add_two] using
      genSpanIter_eq_two_of_two_le hp zero_lt_one (by decide : 2 ≤ 3)
  rw [hthree] at hline
  have hvec : α • basisVec a ha i ∈ genSpanTwoSubmodule E p hp :=
    (mem_genSpanTwoSubmodule_iff E p hp _).mpr hline
  have hp'_sub : p' - p ∈ genSpanTwoSubmodule E p hp :=
    (mem_genSpanTwo_iff_sub_mem E p hp p').mp hp'
  have hsum : (p' - p) + α • basisVec a ha i ∈ genSpanTwoSubmodule E p hp :=
    (genSpanTwoSubmodule E p hp).add_mem hp'_sub hvec
  have hEq : p + ((p' - p) + α • basisVec a ha i) = p' + α • basisVec a ha i := by abel
  rw [mem_genSpanTwoSubmodule_iff, hEq] at hsum
  exact hsum

/-- If $i \in \Lambda(\mathrm{GS}^2(E, p))$ and $p' \in \mathrm{GS}(E, p)$, then
$p' + \alpha e_i \in \mathrm{GS}^2(E, p)$ for every $\alpha \in \mathbb{R}$. -/
theorem add_smul_basisVec_mem_genSpanTwo {E : Set (MaSpace a ha)} {p p' : MaSpace a ha}
    (hp : p ∈ E) {i : ℕ} (hi : i ∈ indexSet (genSpanTwo E p)) (hp' : p' ∈ genSpan E p)
    (α : ℝ) : p' + α • basisVec a ha i ∈ genSpanTwo E p :=
  add_smul_basisVec_mem_genSpanTwo_of_mem_genSpanTwo hp hi (genSpan_subset_genSpanTwo hp hp') α

/-- Coordinate-line containment in `genSpanIter E p r n` for any `2 ≤ n` and `r > 0`. -/
theorem add_smul_basisVec_mem_genSpanIter {E : Set (MaSpace a ha)} {p p' : MaSpace a ha}
    (hp : p ∈ E) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) {i : ℕ}
    (hi : i ∈ indexSet (genSpanIter E p r n)) (hp' : p' ∈ genSpanIter E p r n) (α : ℝ) :
    p' + α • basisVec a ha i ∈ genSpanIter E p r n := by
  have heq : genSpanIter E p r n = genSpanTwo E p := by
    rw [genSpanIter_eq_two_of_two_le hp hr hn, ← genSpanTwo_eq_genSpanIter hp hr]
  rw [heq] at hi hp' ⊢
  exact add_smul_basisVec_mem_genSpanTwo_of_mem_genSpanTwo hp hi hp' α

end CoordinateLines

end Papers.arxiv_2112_13563
