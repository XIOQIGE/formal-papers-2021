module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Cueto-Avellaneda, Daisuke Hirota,
   Takeshi Miura, Antonio M. Peralta, "Exploring new solutions to Tingley's problem for function
   algebras", arXiv:2110.11120, https://arxiv.org/abs/2110.11120. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11120.AbelianJBTriplesStructure

/-!
# Continuous Triple Functional Calculus on Faces (`arXiv:2110.11120`, Section 3)

Formalization of the `C₀^{hom}(X)`-bimodule structure, continuous triple functional calculus
`tripleFuncCalc` on the closed unit ball of `C₀ᵀ(X)`, its compatibility with odd triple powers,
and `Lemma \ref{l functional calculus on faces}` (repaired with `‖f‖ ≤ 1`, together with a
counterexample showing `‖f‖ ≤ 1` is necessary) from Section 3 of Cueto-Avellaneda, Hirota,
Miura, and Peralta (2021), *Exploring new solutions to Tingley's problem for function algebras*
(`arXiv:2110.11120`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_11120

open Filter Topology
open scoped ZeroAtInfty

private abbrev C0T (X : Type*) [TopologicalSpace X] [MulAction Circle X] :=
  circleZeroAtInftySubmodule X

private lemma norm_c0t_le {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    {a : C0T X} {r : ℝ} (hr : 0 ≤ r) (h : ∀ t, ‖a.1 t‖ ≤ r) : ‖a‖ ≤ r :=
  (ZeroAtInftyContinuousMap.norm_le hr).mpr h

private lemma norm_apply_le {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (a : C0T X) (t : X) : ‖a.1 t‖ ≤ ‖a‖ :=
  ZeroAtInftyContinuousMap.norm_coe_le_norm a.1 t

private lemma c0t_smul_apply {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (a : C0T X) (lam : Circle) (t : X) : a.1 (lam • t) = (lam : ℂ) * a.1 t :=
  mem_circleZeroAtInftySubmodule_iff.mp a.2 lam t

/-! ### 1. Commutative C*-algebra `C₀^{hom}(X)` and bimodule multiplication on `C₀ᵀ(X)` -/

section HomSubalgebra

/-- The `𝕋`-invariant continuous subalgebra
`C₀^{hom}(X) = {b ∈ C₀(X, ℂ) : ∀ (λ : 𝕋) (t : X), b (λ • t) = b t}`. -/
def circleHomZeroAtInftySubalgebra (X : Type*) [TopologicalSpace X] [MulAction Circle X] :
    NonUnitalSubalgebra ℂ C₀(X, ℂ) where
  carrier := {b : C₀(X, ℂ) | ∀ (lam : Circle) (t : X), b (lam • t) = b t}
  mul_mem' ha hb lam t := by simp [ha lam t, hb lam t]
  add_mem' ha hb lam t := by simp [ha lam t, hb lam t]
  zero_mem' lam t := by simp
  smul_mem' c b hb lam t := by simp [hb lam t]

/-- Pointwise product of `b ∈ C₀^{hom}(X)` and `a ∈ C₀ᵀ(X)` lies in `C₀ᵀ(X)`. -/
theorem mul_mem_circleZeroAtInfty_of_mem_circleHom {X : Type*} [TopologicalSpace X]
    [MulAction Circle X] {b a : C₀(X, ℂ)}
    (hb : b ∈ circleHomZeroAtInftySubalgebra X) (ha : a ∈ circleZeroAtInftySubmodule X) :
    b * a ∈ circleZeroAtInftySubmodule X := by
  rw [mem_circleZeroAtInftySubmodule_iff] at ha ⊢; intro lam t
  rw [mul_apply, mul_apply, hb lam t, ha lam t]; ring

end HomSubalgebra

/-! ### 2. Continuous triple functional calculus and `Lemma \ref{l functional calculus on faces}` -/

section ContinuousTripleFuncCalc

/-- Canonical `Circle`-action on the closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
scoped instance instMulActionCircleClosedBall :
    MulAction Circle (Metric.closedBall (0 : ℂ) 1) where
  smul lam ζ := ⟨(lam : ℂ) * (ζ : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.mp ζ.2⟩
  one_smul ζ := Subtype.ext (one_mul _)
  mul_smul lam mu ζ := Subtype.ext (mul_assoc (lam : ℂ) (mu : ℂ) (ζ : ℂ))

/-- Radial projection onto the closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
noncomputable def ballProj (z : ℂ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨radialUnitProj z, mem_closedBall_zero_iff.mpr (norm_radialUnitProj_le_one z)⟩

private lemma continuous_ballProj : Continuous ballProj := continuous_radialUnitProj.subtype_mk _

private lemma ballProj_circle_mul (lam : Circle) (z : ℂ) :
    ballProj ((lam : ℂ) * z) = lam • ballProj z :=
  Subtype.ext (radialUnitProj_circle_mul lam z)

private lemma circleZeroAtInfty_closedBall_zero
    (f : C0T (Metric.closedBall (0 : ℂ) 1)) : f.1 ⟨0, by simp⟩ = 0 := by
  have hfix : (-1 : Circle) • (⟨0, by simp⟩ : Metric.closedBall (0 : ℂ) 1) = ⟨0, by simp⟩ := by
    ext; change ((-1 : Circle) : ℂ) * 0 = 0; ring
  have heq := c0t_smul_apply f (-1 : Circle) ⟨0, by simp⟩
  have hm1 : ((-1 : Circle) : ℂ) = -1 := by simp
  rw [hfix, hm1] at heq
  have h2 : (2 : ℂ) * f.1 ⟨0, by simp⟩ = 0 := by linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Continuous triple functional calculus `f_t(a) = f ∘ a` on the closed unit ball of `C₀ᵀ(X)`
for `f ∈ C₀ᵀ(B_ℂ)` (extended outside the unit disk via radial projection). -/
noncomputable def tripleFuncCalc {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (f : circleZeroAtInftySubmodule (Metric.closedBall (0 : ℂ) 1))
    (a : circleZeroAtInftySubmodule X) : circleZeroAtInftySubmodule X :=
  ⟨⟨⟨fun t ↦ f.1 (ballProj (a.1 t)),
      (map_continuous f.1).comp (continuous_ballProj.comp (map_continuous a.1))⟩, by
    have h0 : Tendsto (fun t ↦ f.1 (ballProj (a.1 t))) (cocompact X) (𝓝 (f.1 (ballProj 0))) :=
      ((map_continuous f.1).continuousAt.comp continuous_ballProj.continuousAt).tendsto.comp
        (ZeroAtInftyContinuousMapClass.zero_at_infty a.1)
    have hb0 : ballProj 0 = ⟨0, by simp⟩ :=
      Subtype.ext (radialUnitProj_of_norm_le_one (by norm_num))
    rwa [hb0, circleZeroAtInfty_closedBall_zero f] at h0⟩,
    mem_circleZeroAtInftySubmodule_iff.mpr fun lam t ↦ by
      change f.1 (ballProj (a.1 (lam • t))) = (lam : ℂ) * f.1 (ballProj (a.1 t))
      rw [c0t_smul_apply a, ballProj_circle_mul, c0t_smul_apply f]⟩

/-- Defining equation for `tripleFuncCalc`. -/
theorem tripleFuncCalc_def {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (f : circleZeroAtInftySubmodule (Metric.closedBall (0 : ℂ) 1))
    (a : circleZeroAtInftySubmodule X) (t : X) :
    (tripleFuncCalc f a : C₀(X, ℂ)) t =
      (f : C₀(Metric.closedBall (0 : ℂ) 1, ℂ)) (ballProj ((a : C₀(X, ℂ)) t)) := by
  simp [tripleFuncCalc]

/-- Pointwise evaluation of `tripleFuncCalc f a` when `‖a‖ ≤ 1`. -/
theorem tripleFuncCalc_apply {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (f : circleZeroAtInftySubmodule (Metric.closedBall (0 : ℂ) 1))
    {a : circleZeroAtInftySubmodule X} (ha : ‖a‖ ≤ 1) (t : X) :
    (tripleFuncCalc f a : C₀(X, ℂ)) t = (f : C₀(Metric.closedBall (0 : ℂ) 1, ℂ))
        ⟨(a : C₀(X, ℂ)) t, mem_closedBall_zero_iff.mpr
          ((ZeroAtInftyContinuousMap.norm_coe_le_norm _ t).trans ha)⟩ := by
  rw [tripleFuncCalc_def]; congr 1
  exact Subtype.ext (radialUnitProj_of_norm_le_one ((norm_apply_le a t).trans ha))

/-- For the monomial `f_n(ζ) = ‖ζ‖ ^ (2 * n) * ζ` in `C₀ᵀ(B_ℂ)`, `(f_n)_t(a)` coincides with
the odd triple power `a^{[2n+1]}` for `‖a‖ ≤ 1`. -/
theorem tripleFuncCalc_oddPow {X : Type*} [TopologicalSpace X] [MulAction Circle X] (n : ℕ)
    {a : circleZeroAtInftySubmodule X} (ha : ‖a‖ ≤ 1) :
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    let f_n : circleZeroAtInftySubmodule (Metric.closedBall (0 : ℂ) 1) :=
      circleZeroAtInfty_ofCompact (fun ζ ↦ ((‖(ζ : ℂ)‖ ^ (2 * n) : ℝ) : ℂ) * (ζ : ℂ))
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.norm.pow (2 * n))).mul
          continuous_subtype_val)
        fun lam ζ ↦ by
          change ((‖(lam : ℂ) * (ζ : ℂ)‖ ^ (2 * n) : ℝ) : ℂ) * ((lam : ℂ) * (ζ : ℂ)) =
            (lam : ℂ) * (((‖(ζ : ℂ)‖ ^ (2 * n) : ℝ) : ℂ) * (ζ : ℂ))
          rw [norm_mul, Circle.norm_coe, one_mul]; ring
    (tripleFuncCalc f_n a : C₀(X, ℂ)) = tripleOddPow (a : C₀(X, ℂ)) n := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  ext t; rw [tripleFuncCalc_apply _ ha t, circleZeroAtInfty_ofCompact_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih
    rw [tripleOddPow_succ]
    have hmul : a.1 t * star (a.1 t) = ((‖a.1 t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc ((‖a.1 t‖ ^ (2 * (n + 1)) : ℝ) : ℂ) * a.1 t
        = ((‖a.1 t‖ ^ (2 * n) : ℝ) : ℂ) * (a.1 t * star (a.1 t)) * a.1 t := by
          rw [hmul, ← Complex.ofReal_mul, ← pow_add,
            show 2 * n + 2 = 2 * (n + 1) by ring]
      _ = a.1 t * star (a.1 t) * (((‖a.1 t‖ ^ (2 * n) : ℝ) : ℂ) * a.1 t) := by ring
      _ = tripleProd a.1 a.1 (tripleOddPow a.1 n) t := by rw [tripleProd_apply, ih]

private lemma continuous_piecewise_le {α : Type*} [TopologicalSpace α] (a : ℝ)
    {f g : ℝ → α} (hf : Continuous f) (hg : Continuous g) (heq : f a = g a) :
    Continuous fun r : ℝ ↦ if r ≤ a then f r else g r := by
  refine continuousOn_univ.mp ((Set.Iic_union_Ici (a := a)) ▸ ContinuousOn.union_of_isClosed
    (hf.continuousOn.congr fun (r : ℝ) (hr : r ≤ a) ↦ by simp [hr])
    (hg.continuousOn.congr fun (r : ℝ) (hr : a ≤ r) ↦ by
      split_ifs with hle; · rw [le_antisymm hle hr, heq]
      · rfl) isClosed_Iic isClosed_Ici)

private noncomputable def radialTruncProfile (fr : ℝ → ℂ) (ε r : ℝ) : ℂ := if r ≤ ε / 2 then 0
  else if r ≤ ε then (((2 * (r - ε / 2)) / ε : ℝ) : ℂ) * fr ε
  else if r ≤ 1 - 2 * ε then fr r
  else if r ≤ 1 - ε then
    ((((1 - ε) - r) / ε : ℝ) : ℂ) * fr (1 - 2 * ε) + (((r - (1 - 2 * ε)) / ε : ℝ) : ℂ) * 1
  else 1

private lemma continuous_radialTruncProfile {fr : ℝ → ℂ} (hfr : Continuous fr)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) : Continuous (radialTruncProfile fr ε) := by
  have h1 : Continuous fun r : ℝ ↦ (((2 * (r - ε / 2)) / ε : ℝ) : ℂ) * fr ε :=
    (Complex.continuous_ofReal.comp
      (((continuous_id.sub continuous_const).const_mul (2 : ℝ)).div_const ε)).mul continuous_const
  have h2 : Continuous fun r : ℝ ↦
      ((((1 - ε) - r) / ε : ℝ) : ℂ) * fr (1 - 2 * ε) + (((r - (1 - 2 * ε)) / ε : ℝ) : ℂ) * 1 :=
    ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).div_const ε)).mul
      continuous_const).add
      ((Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div_const ε)).mul
        continuous_const)
  have hp4 := continuous_piecewise_le (1 - ε) h2 (continuous_const (y := (1 : ℂ))) (by
    rw [show ((1 - ε) - (1 - ε)) / ε = 0 by simp,
      show ((1 - ε) - (1 - 2 * ε)) / ε = 1 by field_simp; ring]; simp)
  have hp3 := continuous_piecewise_le (1 - 2 * ε) hfr hp4 (by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (show 1 - 2 * ε ≤ 1 - ε by linarith) h,
      show ((1 - ε) - (1 - 2 * ε)) / ε = 1 by field_simp; ring,
      show ((1 - 2 * ε) - (1 - 2 * ε)) / ε = 0 by simp]; simp)
  have hp2 := continuous_piecewise_le ε h1 hp3 (by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (show ε ≤ 1 - 2 * ε by linarith) h,
      show (2 * (ε - ε / 2)) / ε = 1 by field_simp; ring]; simp)
  exact continuous_piecewise_le (ε / 2) continuous_const hp2 (by simp [show ε / 2 ≤ ε by linarith])

private lemma norm_radialTruncProfile_le_one {fr : ℝ → ℂ} (hfr : ∀ r, ‖fr r‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (r : ℝ) : ‖radialTruncProfile fr ε r‖ ≤ 1 := by
  unfold radialTruncProfile; split_ifs with h1 h2 h3 h4
  · simp
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith)
    hε.le)]; exact (mul_le_mul_of_nonneg_right ((div_le_one hε).mpr (by linarith))
      (norm_nonneg _)).trans (by simpa using hfr ε)
  · exact hfr r
  · have ha : 0 ≤ ((1 - ε) - r) / ε := div_nonneg (by linarith) hε.le
    have hb : 0 ≤ (r - (1 - 2 * ε)) / ε := div_nonneg (by linarith) hε.le
    have hab : ((1 - ε) - r) / ε + (r - (1 - 2 * ε)) / ε = 1 := by field_simp; ring
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb, norm_one]
    nlinarith [hfr (1 - 2 * ε)]
  · simp

private lemma norm_sub_half_eps_radialTruncProfile_le {fr : ℝ → ℂ} (hfr : ∀ r, ‖fr r‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖(r : ℂ) - ((ε / 2 : ℝ) : ℂ) * radialTruncProfile fr ε r‖ ≤ 1 - ε / 2 := by
  have hprof := norm_radialTruncProfile_le_one hfr hε hε4 r
  have htri : ‖(r : ℂ) - ((ε / 2 : ℝ) : ℂ) * radialTruncProfile fr ε r‖ ≤ r + ε / 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (half_pos hε).le]; nlinarith
  unfold radialTruncProfile at htri ⊢; split_ifs at htri ⊢ with h1 h2 h3 h4
  · simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; linarith
  · linarith
  · linarith
  · linarith
  · rw [mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]; linarith

private lemma dist_radialTruncProfile_lt {fr : ℝ → ℂ} (hf0 : fr 0 = 0) (hf1 : fr 1 = 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε4 : ε < 1 / 4)
    (hunif : ∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
      |r₁ - r₂| < 3 * ε → ‖fr r₁ - fr r₂‖ < δ / 2)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : ‖fr r - radialTruncProfile fr ε r‖ < δ := by
  unfold radialTruncProfile; split_ifs with h1 h2 h3 h4
  · rw [← hf0]; exact (hunif r ⟨hr0, hr1⟩ 0 ⟨le_rfl, zero_le_one⟩
      (by rw [sub_zero, abs_of_nonneg hr0]; linarith)).trans (half_lt_self hδ)
  · set α : ℝ := 2 * (r - ε / 2) / ε
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hε.le
    have hα1 : α ≤ 1 := (div_le_one hε).mpr (by linarith)
    rw [show fr r - (α : ℂ) * fr ε = (fr r - fr ε) + (((1 - α : ℝ) : ℂ) * (fr ε - fr 0)) by
      rw [hf0]; simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_zero]; ring]
    have hd1 := hunif r ⟨hr0, hr1⟩ ε ⟨hε.le, by linarith⟩
      (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
    have hd2 := hunif ε ⟨hε.le, by linarith⟩ 0 ⟨le_rfl, zero_le_one⟩
      (by rw [sub_zero, abs_of_nonneg hε.le]; linarith)
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith [norm_nonneg (fr ε - fr 0)]
  · simp [hδ]
  · set α : ℝ := ((1 - ε) - r) / ε; set β : ℝ := (r - (1 - 2 * ε)) / ε
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hε.le
    have hβ0 : 0 ≤ β := div_nonneg (by linarith) hε.le
    have hαβ : α + β = 1 := by simp only [α, β]; field_simp; ring
    rw [show fr r - ((α : ℂ) * fr (1 - 2 * ε) + (β : ℂ) * 1) =
        (α : ℂ) * (fr r - fr (1 - 2 * ε)) + (β : ℂ) * (fr r - fr 1) by
      have hαβc : (α : ℂ) + (β : ℂ) = 1 := by exact_mod_cast hαβ
      rw [hf1]
      calc fr r - ((α : ℂ) * fr (1 - 2 * ε) + (β : ℂ) * 1)
          = ((α : ℂ) + (β : ℂ)) * fr r - ((α : ℂ) * fr (1 - 2 * ε) + (β : ℂ) * 1) := by
            rw [hαβc, one_mul]
        _ = _ := by ring]
    have hd1 := hunif r ⟨hr0, hr1⟩ (1 - 2 * ε) ⟨by linarith, by linarith⟩
      (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hd2 := hunif r ⟨hr0, hr1⟩ 1 ⟨zero_le_one, le_rfl⟩
      (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα0,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ0]; nlinarith
  · rw [← hf1]; exact (hunif r ⟨hr0, hr1⟩ 1 ⟨zero_le_one, le_rfl⟩
      (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)).trans (half_lt_self hδ)

private noncomputable def radialTruncFun
    (f : C0T (Metric.closedBall (0 : ℂ) 1)) {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    C0T (Metric.closedBall (0 : ℂ) 1) := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let fr : ℝ → ℂ := fun r ↦ f.1 (ballProj (r : ℂ))
  have hfr_cont : Continuous fr :=
    (map_continuous f.1).comp (continuous_ballProj.comp Complex.continuous_ofReal)
  let prof := radialTruncProfile fr ε
  have hprof_cont : Continuous prof := continuous_radialTruncProfile hfr_cont hε hε4
  let raw : Metric.closedBall (0 : ℂ) 1 → ℂ := fun ζ ↦
    if ‖(ζ : ℂ)‖ ≤ ε / 2 then 0 else ((‖(ζ : ℂ)‖⁻¹ : ℝ) : ℂ) * (ζ : ℂ) * prof ‖(ζ : ℂ)‖
  have hraw_cont : Continuous raw := by
    have hunion : {ζ : Metric.closedBall (0 : ℂ) 1 | ‖(ζ : ℂ)‖ ≤ ε / 2} ∪
        {ζ : Metric.closedBall (0 : ℂ) 1 | ε / 2 ≤ ‖(ζ : ℂ)‖} = Set.univ := by
      ext ζ; simp [le_total ‖(ζ : ℂ)‖ (ε / 2)]
    refine continuousOn_univ.mp (hunion ▸ ContinuousOn.union_of_isClosed
      (continuousOn_const.congr fun ζ (hζ : ‖(ζ : ℂ)‖ ≤ ε / 2) ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hζ h)
      ((((Complex.continuous_ofReal.comp_continuousOn
          ((continuous_subtype_val.norm.continuousOn).inv₀
            fun ζ (hζ : ε / 2 ≤ ‖(ζ : ℂ)‖) ↦ ne_of_gt (lt_of_lt_of_le (half_pos hε) hζ))).mul
          continuous_subtype_val.continuousOn).mul
          (hprof_cont.comp continuous_subtype_val.norm).continuousOn).congr
        fun ζ (hζ : ε / 2 ≤ ‖(ζ : ℂ)‖) ↦ by
          dsimp [raw]; split_ifs with hle
          · have heq : ‖(ζ : ℂ)‖ = ε / 2 := le_antisymm hle hζ
            simp [prof, radialTruncProfile, heq]
          · rfl)
      (isClosed_le continuous_subtype_val.norm continuous_const)
      (isClosed_le continuous_const continuous_subtype_val.norm))
  refine circleZeroAtInfty_ofCompact raw hraw_cont fun lam ζ ↦ ?_
  have hnorm : ‖((lam • ζ : Metric.closedBall (0 : ℂ) 1) : ℂ)‖ = ‖(ζ : ℂ)‖ := by
    change ‖(lam : ℂ) * (ζ : ℂ)‖ = ‖(ζ : ℂ)‖; rw [norm_mul, Circle.norm_coe, one_mul]
  dsimp [raw]; rw [hnorm]; split_ifs
  · simp
  · change ((‖(ζ : ℂ)‖⁻¹ : ℝ) : ℂ) * ((lam : ℂ) * (ζ : ℂ)) * prof ‖(ζ : ℂ)‖ = _; ring

private lemma radialTruncFun_apply
    (f : C0T (Metric.closedBall (0 : ℂ) 1)) {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4)
    (ζ : Metric.closedBall (0 : ℂ) 1) :
    (radialTruncFun f hε hε4).1 ζ =
      if ‖(ζ : ℂ)‖ ≤ ε / 2 then 0
      else ((‖(ζ : ℂ)‖⁻¹ : ℝ) : ℂ) * (ζ : ℂ) *
        radialTruncProfile (fun r ↦ f.1 (ballProj (r : ℂ))) ε ‖(ζ : ℂ)‖ := by
  rw [radialTruncFun, circleZeroAtInfty_ofCompact_apply]

/-- **Continuous triple functional calculus on norm-closed faces**
(`Lemma \ref{l functional calculus on faces}`, `main.tex:1209–1225`):
if `F` is a norm-closed face of the closed unit ball of `C₀ᵀ(X)` and `f ∈ C₀ᵀ(B_ℂ)` satisfies
`‖f‖ ≤ 1` and `f(z) = z` for all `z ∈ 𝕋`, then `tripleFuncCalc f a ∈ F` for every `a ∈ F`. -/
theorem tripleFuncCalc_mem_face_of_norm_le_one
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    {X : Set E} (hX : IsPrincipalCircleBundle X)
    {F : Set (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X)}
    (hF : IsFaceOf
      (Metric.closedBall (0 : (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X)) 1) F)
    (hF_closed : IsClosed F)
    {f : circleZeroAtInftySubmodule (Metric.closedBall (0 : ℂ) 1)}
    (hf_norm : ‖f‖ ≤ 1)
    (hf_circle : ∀ z : Circle,
      (f : C₀(Metric.closedBall (0 : ℂ) 1, ℂ)) ⟨(z : ℂ), by simp⟩ = (z : ℂ))
    {a : (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X)}
    (haF : a ∈ F) :
    let _ := hX.mulActionCircle
    tripleFuncCalc f a ∈ F := by
  let _ := hX.mulActionCircle
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hF_parts := (@isFaceOf_def
    (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X) _ _
    (Metric.closedBall (0 : (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X)) 1)
    F).mp hF
  have hF_sub := hF_parts.1; have hF_face := hF_parts.2.2
  have ha_norm : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.mp (hF_sub haF)
  let fr : ℝ → ℂ := fun r ↦ f.1 (ballProj (r : ℂ))
  have hfr_cont : Continuous fr :=
    (map_continuous f.1).comp (continuous_ballProj.comp Complex.continuous_ofReal)
  have hfr_norm (r : ℝ) : ‖fr r‖ ≤ 1 := (norm_apply_le f _).trans hf_norm
  have hfr0 : fr 0 = 0 := by
    have hb0 : ballProj 0 = ⟨0, by simp⟩ :=
      Subtype.ext (radialUnitProj_of_norm_le_one (by norm_num))
    dsimp [fr]; rw [hb0]; exact circleZeroAtInfty_closedBall_zero f
  have hfr1 : fr 1 = 1 := by
    have hb1 : ballProj 1 = ⟨((1 : Circle) : ℂ), by simp⟩ :=
      Subtype.ext (radialUnitProj_of_norm_le_one (by norm_num))
    dsimp [fr]; rw [hb1]; simpa using hf_circle 1
  have hf_polar (ζ : Metric.closedBall (0 : ℂ) 1) (hζ0 : (ζ : ℂ) ≠ 0) :
      f.1 ζ = ((‖(ζ : ℂ)‖⁻¹ : ℝ) : ℂ) * (ζ : ℂ) * fr ‖(ζ : ℂ)‖ := by
    have hr_pos : 0 < ‖(ζ : ℂ)‖ := norm_pos_iff.mpr hζ0
    have hr_le1 : ‖(ζ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp ζ.2
    let lam : Circle := ⟨((‖(ζ : ℂ)‖⁻¹ : ℝ) : ℂ) * (ζ : ℂ), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne'])⟩
    have hζ_eq : ζ = lam • ballProj (‖(ζ : ℂ)‖ : ℂ) := by
      ext; change (ζ : ℂ) = (lam : ℂ) * radialUnitProj (‖(ζ : ℂ)‖ : ℂ)
      rw [radialUnitProj_of_norm_le_one (by simpa [abs_of_nonneg hr_pos.le] using hr_le1)]
      dsimp [lam]; push_cast; field_simp [hr_pos.ne']
    conv_lhs => rw [hζ_eq]; rw [c0t_smul_apply f]
  let idBall : C0T (Metric.closedBall (0 : ℂ) 1) :=
    circleZeroAtInfty_ofCompact (fun ζ ↦ (ζ : ℂ)) continuous_subtype_val fun _ _ ↦ rfl
  rw [← closure_eq_iff_isClosed.mpr hF_closed, Metric.mem_closure_iff]; intro δ hδ
  obtain ⟨η, hη_pos, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).uniformContinuousOn_of_continuous
      hfr_cont.continuousOn) (δ / 4) (by positivity)
  let ε : ℝ := min (η / 4) (1 / 8); have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε4 : ε < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have h3ε : 3 * ε < η := by linarith [min_le_left (η / 4) (1 / 8 : ℝ)]
  let fε := radialTruncFun f hε hε4; let gε : C0T (Metric.closedBall (0 : ℂ) 1) :=
    ((1 - ε / 2)⁻¹ : ℝ) • (idBall - ((ε / 2 : ℝ) : ℂ) • fε)
  have hfε_norm : ‖fε‖ ≤ 1 := by
    refine norm_c0t_le zero_le_one fun ζ ↦ ?_
    dsimp [fε]; rw [radialTruncFun_apply]
    split_ifs with hle
    · simp
    · have hpos : 0 < ‖(ζ : ℂ)‖ := by linarith
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne', one_mul]
      exact norm_radialTruncProfile_le_one hfr_norm hε hε4 _
  have hg_pt (ζ : Metric.closedBall (0 : ℂ) 1) :
      gε.1 ζ = (((1 - ε / 2)⁻¹ : ℝ) : ℂ) * ((ζ : ℂ) - ((ε / 2 : ℝ) : ℂ) * fε.1 ζ) := by
    dsimp [gε, idBall]; simp [Complex.real_smul, circleZeroAtInfty_ofCompact_apply]
  have hgε_norm : ‖gε‖ ≤ 1 := by
    have h1e : 0 < 1 - ε / 2 := by linarith
    refine norm_c0t_le zero_le_one fun ζ ↦ ?_
    rw [hg_pt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr h1e), inv_mul_le_iff₀ h1e, mul_one]
    by_cases hζ0 : (ζ : ℂ) = 0
    · have hfε0 : fε.1 ζ = 0 := by
        dsimp [fε]; rw [radialTruncFun_apply]; simp [hζ0, (half_pos hε).le]
      simp [hζ0, hfε0]; linarith
    · have hpos : 0 < ‖(ζ : ℂ)‖ := norm_pos_iff.mpr hζ0
      have hle1 : ‖(ζ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp ζ.2
      have hfε_eq : fε.1 ζ =
          ((‖(ζ : ℂ)‖⁻¹ : ℝ) : ℂ) * (ζ : ℂ) * radialTruncProfile fr ε ‖(ζ : ℂ)‖ := by
        dsimp [fε]; rw [radialTruncFun_apply]; split_ifs with hle
        · rw [show radialTruncProfile fr ε ‖(ζ : ℂ)‖ = 0 from
            ite_eq_left_iff.mpr fun h ↦ absurd hle h, mul_zero]
        · rfl
      have hfactor : (ζ : ℂ) - ((ε / 2 : ℝ) : ℂ) * fε.1 ζ =
          (((‖(ζ : ℂ)‖⁻¹ : ℝ) : ℂ) * (ζ : ℂ)) *
            ((‖(ζ : ℂ)‖ : ℂ) - ((ε / 2 : ℝ) : ℂ) * radialTruncProfile fr ε ‖(ζ : ℂ)‖) := by
        rw [hfε_eq, Complex.ofReal_inv]; field_simp [hpos.ne']
      rw [hfactor, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne', one_mul]
      exact norm_sub_half_eps_radialTruncProfile_le hfr_norm hε hε4 (norm_nonneg _) hle1
  have hfε_mem : tripleFuncCalc fε a ∈ Metric.closedBall (0 : C0T X) 1 := by
    rw [mem_closedBall_zero_iff]; refine norm_c0t_le zero_le_one fun t ↦ ?_
    change ‖(tripleFuncCalc fε a).1 t‖ ≤ 1; rw [tripleFuncCalc_def]
    exact (norm_apply_le fε _).trans hfε_norm
  have hgε_mem : tripleFuncCalc gε a ∈ Metric.closedBall (0 : C0T X) 1 := by
    rw [mem_closedBall_zero_iff]; refine norm_c0t_le zero_le_one fun t ↦ ?_
    change ‖(tripleFuncCalc gε a).1 t‖ ≤ 1; rw [tripleFuncCalc_def]
    exact (norm_apply_le gε _).trans hgε_norm
  have hcomb : (1 - ε / 2) • tripleFuncCalc gε a + (ε / 2) • tripleFuncCalc fε a = a := by
    ext t; change (1 - ε / 2) • (tripleFuncCalc gε a).1 t +
      (ε / 2) • (tripleFuncCalc fε a).1 t = a.1 t
    rw [tripleFuncCalc_apply gε ha_norm t, tripleFuncCalc_apply fε ha_norm t]
    set ζ : Metric.closedBall (0 : ℂ) 1 := ⟨a.1 t,
      mem_closedBall_zero_iff.mpr ((norm_apply_le a t).trans ha_norm)⟩
    rw [hg_pt]
    have h1e : (1 - (ε : ℂ) / 2) ≠ 0 := by exact_mod_cast (show 1 - ε / 2 ≠ 0 by linarith)
    have h2e : (2 - (ε : ℂ)) ≠ 0 := by exact_mod_cast (show 2 - ε ≠ 0 by linarith)
    dsimp [ζ]; simp only [Complex.ofReal_inv, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [h1e, h2e]; ring
  refine ⟨tripleFuncCalc fε a, (hF_face hgε_mem hfε_mem (half_pos hε) (by linarith)
      (by rwa [hcomb] : (1 - ε / 2) • tripleFuncCalc gε a + (ε / 2) • tripleFuncCalc fε a ∈ F)).2,
    ?_⟩
  rw [dist_eq_norm]
  have hpt_lt (t : X) : ‖(tripleFuncCalc f a).1 t - (tripleFuncCalc fε a).1 t‖ < δ / 2 := by
    rw [tripleFuncCalc_apply f ha_norm t, tripleFuncCalc_apply fε ha_norm t]
    set ζ : Metric.closedBall (0 : ℂ) 1 := ⟨a.1 t,
      mem_closedBall_zero_iff.mpr ((norm_apply_le a t).trans ha_norm)⟩
    by_cases hζ0 : (ζ : ℂ) = 0
    · have hζeq : ζ = ⟨0, by simp⟩ := Subtype.ext hζ0
      have hfε0 : fε.1 ζ = 0 := by
        dsimp [fε]; rw [radialTruncFun_apply]; simp [hζ0, (half_pos hε).le]
      rw [hfε0, hζeq, circleZeroAtInfty_closedBall_zero f, sub_zero, norm_zero]; exact half_pos hδ
    · have hpos : 0 < ‖(ζ : ℂ)‖ := norm_pos_iff.mpr hζ0
      have hle1 : ‖(ζ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp ζ.2
      have hfε_eq : fε.1 ζ =
          ((‖(ζ : ℂ)‖⁻¹ : ℝ) : ℂ) * (ζ : ℂ) * radialTruncProfile fr ε ‖(ζ : ℂ)‖ := by
        dsimp [fε]; rw [radialTruncFun_apply]; split_ifs with hle
        · rw [show radialTruncProfile fr ε ‖(ζ : ℂ)‖ = 0 from
            ite_eq_left_iff.mpr fun h ↦ absurd hle h, mul_zero]
        · rfl
      rw [hf_polar ζ hζ0, hfε_eq, ← mul_sub, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne', one_mul]
      simp only [Real.dist_eq, Complex.dist_eq] at hunif
      exact dist_radialTruncProfile_lt hfr0 hfr1 (half_pos hδ) hε hε4
        (fun r₁ hr₁ r₂ hr₂ hr12 ↦ by linarith [hunif r₁ hr₁ r₂ hr₂ (hr12.trans h3ε)])
        (norm_nonneg _) hle1
  exact (norm_c0t_le (half_pos hδ).le fun t ↦ (hpt_lt t).le).trans_lt (half_lt_self hδ)

/-- Counterexample showing that the norm bound `‖f‖ ≤ 1` cannot be omitted in
`tripleFuncCalc_mem_face_of_norm_le_one`: on `X = Circle ⊆ ℂ` with `F = B_{C₀ᵀ(X)}`, the function
`f(ζ) = (1 + 4 * (1 - ‖ζ‖)) * ζ` belongs to `C₀ᵀ(B_ℂ)` and is the identity on `𝕋`, yet
`a(x) = (1 / 2) * x` lies in `F` while `‖tripleFuncCalc f a‖ = 3 / 2 > 1`, so
`tripleFuncCalc f a ∉ F`. -/
theorem functional_calculus_face_without_norm_bound_counterexample :
    ∃ (X : Set ℂ) (hX : IsPrincipalCircleBundle X)
      (F : Set (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X))
      (f : circleZeroAtInftySubmodule (Metric.closedBall (0 : ℂ) 1))
      (a : (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X)),
      let _ := hX.mulActionCircle
      IsFaceOf (Metric.closedBall (0 : circleZeroAtInftySubmodule X) 1) F ∧
      IsClosed F ∧
      (∀ z : Circle, (f : C₀(Metric.closedBall (0 : ℂ) 1, ℂ)) ⟨(z : ℂ), by simp⟩ = (z : ℂ)) ∧
      a ∈ F ∧
      tripleFuncCalc f a ∉ F := by
  let X : Set ℂ := Metric.sphere (0 : ℂ) 1
  have hX : IsPrincipalCircleBundle X := isPrincipalCircleBundle_sphere_one
  let _ := hX.mulActionCircle
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let B := Metric.closedBall (0 : C0T X) 1; have hFaceB : IsFaceOf B B :=
    (isFaceOf_def B B).mpr ⟨Set.Subset.rfl, convex_closedBall _ _, fun _ _ hx hy _ _ _ _ ↦ ⟨hx, hy⟩⟩
  let f : C0T (Metric.closedBall (0 : ℂ) 1) := circleZeroAtInfty_ofCompact
    (fun ζ ↦ ((1 + 4 * (1 - ‖(ζ : ℂ)‖) : ℝ) : ℂ) * (ζ : ℂ))
    ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
      (continuous_const.sub continuous_subtype_val.norm)))).mul continuous_subtype_val)
    fun lam ζ ↦ by
      change ((1 + 4 * (1 - ‖(lam : ℂ) * (ζ : ℂ)‖) : ℝ) : ℂ) * ((lam : ℂ) * (ζ : ℂ)) =
        (lam : ℂ) * (((1 + 4 * (1 - ‖(ζ : ℂ)‖) : ℝ) : ℂ) * (ζ : ℂ))
      rw [norm_mul, Circle.norm_coe, one_mul]; ring
  let a : C0T X := circleZeroAtInfty_ofCompact (fun x ↦ (1 / 2 : ℂ) * (x : ℂ))
    (continuous_const.mul continuous_subtype_val) fun lam x ↦ by
      change (1 / 2 : ℂ) * ((lam : ℂ) * (x : ℂ)) = (lam : ℂ) * ((1 / 2 : ℂ) * (x : ℂ)); ring
  have ha_norm : ‖a‖ ≤ 1 := norm_c0t_le zero_le_one fun x ↦ by
    dsimp [a]; rw [circleZeroAtInfty_ofCompact_apply]
    have hx1 : ‖(x : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    rw [norm_mul, hx1, mul_one]; norm_num
  refine ⟨X, hX, B, f, a, hFaceB, Metric.isClosed_closedBall, fun z ↦ ?_,
    mem_closedBall_zero_iff.mpr ha_norm, fun hmem ↦ ?_⟩
  · dsimp [f]; rw [circleZeroAtInfty_ofCompact_apply]; simp [Circle.norm_coe]
  · let x₀ : X := ⟨1, by simp [X]⟩
    have hval : (tripleFuncCalc f a).1 x₀ = (3 / 2 : ℂ) := by
      rw [tripleFuncCalc_apply f ha_norm x₀]
      dsimp [f]; rw [circleZeroAtInfty_ofCompact_apply]
      dsimp [a]; rw [circleZeroAtInfty_ofCompact_apply]
      dsimp [x₀]; norm_num
    have hle1 : ‖(tripleFuncCalc f a).1 x₀‖ ≤ 1 :=
      (norm_apply_le _ x₀).trans (mem_closedBall_zero_iff.mp hmem)
    rw [hval] at hle1; norm_num at hle1

end ContinuousTripleFuncCalc

end Papers.arxiv_2110_11120
