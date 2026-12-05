module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881,
   https://arxiv.org/abs/2101.09881. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09881.CutDownCalculus

import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
import PaperLib.Analysis.OperatorSpace.Choi
import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Purely Positive Elements and CP Pushforward of Diagonal Compressions

Purely positive elements $a \in A_+$, spectral gap and $C_0(0, 1]$ bump-function comparison
(Theorem 2.3 (2) of `arXiv:2101.09881v1`), nonzero orthogonal positive elements below $a$,
multiplicative defect bounds for orthogonal approximate decompositions, and completely positive
pushforward inequalities for rectangular diagonal Cuntz compressions, formalized in Lean with
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».IsPurelyPositive`,
  `Papers.«arxiv-2101.09881».not_isPurelyPositive_iff_exists_isStarProjection`,
  `Papers.«arxiv-2101.09881».quasispectrum_inter_Ioo_nonempty_of_isPurelyPositive`,
  `Papers.«arxiv-2101.09881».cfcₙ_ne_zero_and_cutDown_add_cuntzSubequiv_of_isPurelyPositive`,
  `Papers.«arxiv-2101.09881».exists_pos_orthog_cutDown_of_isPurelyPositive`: purely positive
  elements, $C_0(0, 1]$ bump-function comparison, and nonzero orthogonal positive elements.
- `Papers.«arxiv-2101.09881».norm_orthog_decomp_mul_sub_le`,
  `Papers.«arxiv-2101.09881».sum_ofLevelOne_cutDown_map_le_of_diag_compression`,
  `Papers.«arxiv-2101.09881».sum_ofLevelOne_cutDown_map_le_sum_cutDown_of_diag_compression`:
  multiplicative defect of orthogonal decompositions and CP pushforward of diagonal compressions.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`.
- Section 2, Theorem 2.3 (2) (`\label{thm:2.1}`, lines 162--165).

## Formalization notes

None.

## Implementation notes

Theorem 2.3 (2) (`\label{thm:2.1}`, line 163) takes $f \in C_0(0, 1]$ supported in $(0, \eta)$
for contractive positive elements ($\sigma(a) \subseteq [0, 1]$);
`cfcₙ_ne_zero_and_cutDown_add_cuntzSubequiv_of_isPurelyPositive` states `‖a‖ ≤ 1` explicitly,
while `exists_pos_orthog_cutDown_of_isPurelyPositive` constructs a nonzero orthogonal positive
element without assuming `‖a‖ ≤ 1`.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix

namespace Papers.arxiv_2101_09881

/-! ### Part 1: Purely Positive Elements and Bump-Function Comparison -/

section PurelyPositiveBasic
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- An element $a \in A$ is *purely positive* if $0 \le a$ and $a$ is not Cuntz equivalent to any
$*$-projection $p \in A$. -/
@[expose] def IsPurelyPositive (a : A) : Prop :=
  0 ≤ a ∧ ¬ ∃ p : A, IsStarProjection p ∧ CStarAlgebra.CuntzEquiv a p

/-- Definitional equation for `IsPurelyPositive`. -/
lemma isPurelyPositive_def (a : A) :
    IsPurelyPositive a = (0 ≤ a ∧ ¬ ∃ p : A, IsStarProjection p ∧ CStarAlgebra.CuntzEquiv a p) :=
  rfl

/-- Defining characterization of `IsPurelyPositive`. -/
@[grind =] lemma isPurelyPositive_iff {a : A} :
    IsPurelyPositive a ↔ 0 ≤ a ∧ ¬ ∃ p : A, IsStarProjection p ∧ CStarAlgebra.CuntzEquiv a p :=
  Iff.rfl

/-- Every purely positive element is nonnegative. -/
lemma IsPurelyPositive.nonneg {a : A} (h : IsPurelyPositive a) : 0 ≤ a := h.1

/-- A positive element $a \in A_+$ fails `IsPurelyPositive` iff it is Cuntz equivalent to a
$*$-projection in $A$. -/
theorem not_isPurelyPositive_iff_exists_isStarProjection {a : A} (ha : 0 ≤ a) :
    ¬ IsPurelyPositive a ↔ ∃ p : A, IsStarProjection p ∧ CStarAlgebra.CuntzEquiv a p := by
  simp [IsPurelyPositive, ha]

end PurelyPositiveBasic

section PurelyPositiveCalculus
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every purely positive element is nonzero ($0$ is a $*$-projection). -/
lemma IsPurelyPositive.ne_zero {a : A} (h : IsPurelyPositive a) : a ≠ 0 := by
  rintro rfl; exact h.2 ⟨0, .zero A, CStarAlgebra.CuntzEquiv.refl le_rfl⟩

/-- If $a \in A$ is purely positive, then $\sigma_{\mathbb{R}}'(a) \cap (0, \eta) \ne \emptyset$
for every $\eta > 0$. -/
theorem quasispectrum_inter_Ioo_nonempty_of_isPurelyPositive {a : A} (ha : IsPurelyPositive a)
    {η : ℝ} (hη : 0 < η) :
    (quasispectrum ℝ a ∩ Set.Ioo 0 η).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have ha_sa : IsSelfAdjoint a := ha.nonneg.isSelfAdjoint
  have hgap : ∀ t ∈ quasispectrum ℝ a, t = 0 ∨ η ≤ t := fun t ht ↦ by
    rcases (quasispectrum_nonneg_of_nonneg a ha.nonneg t ht).eq_or_lt with rfl | hpos
    · exact Or.inl rfl
    · refine Or.inr (le_of_not_gt fun hlt ↦ ?_)
      have hmem : t ∈ quasispectrum ℝ a ∩ Set.Ioo 0 η := ⟨ht, hpos, hlt⟩
      rw [hemp] at hmem; exact hmem
  let pf : ℝ → ℝ := CStarAlgebra.plateauFun η
  have hpf_c : Continuous pf := CStarAlgebra.continuous_plateauFun η
  have hpf0 : pf 0 = 0 := CStarAlgebra.plateauFun_zero η
  have hpf_one {t : ℝ} (hge : η ≤ t) : pf t = 1 := by
    dsimp [pf]; rw [CStarAlgebra.plateauFun_apply,
      max_eq_left (div_pos (lt_of_lt_of_le hη hge) hη).le, min_eq_right ((one_le_div hη).mpr hge)]
  let p : A := cfcₙ pf a
  have hp_proj : IsStarProjection p := by
    refine ⟨?_, IsSelfAdjoint.cfcₙ⟩; rw [IsIdempotentElem]; dsimp [p]
    rw [← cfcₙ_mul pf pf a hpf_c.continuousOn hpf0 hpf_c.continuousOn hpf0]
    refine cfcₙ_congr fun t ht ↦ ?_
    rcases hgap t ht with rfl | hge
    · rw [hpf0, mul_zero]
    · rw [hpf_one hge, mul_one]
  have hap : CStarAlgebra.CuntzSubequiv a p := by
    let sf : ℝ → ℝ := fun t ↦ Real.sqrt (max t 0)
    have hsf_c : Continuous sf := Real.continuous_sqrt.comp (continuous_id.max continuous_const)
    have hsf0 : sf 0 = 0 := by simp [sf]
    have hcsa : IsSelfAdjoint (cfcₙ sf a) := .cfcₙ
    have heq : star (cfcₙ sf a) * p * cfcₙ sf a = a := by
      rw [hcsa.star_eq]; dsimp [p]
      rw [← cfcₙ_mul sf pf a hsf_c.continuousOn hsf0 hpf_c.continuousOn hpf0,
        ← cfcₙ_mul (fun t ↦ sf t * pf t) sf a (hsf_c.mul hpf_c).continuousOn (by simp [hsf0])
          hsf_c.continuousOn hsf0]
      conv_rhs => rw [← cfcₙ_id' ℝ a ha_sa]
      refine cfcₙ_congr fun t ht ↦ ?_
      rcases hgap t ht with rfl | hge
      · simp [hsf0]
      · have ht0 : 0 ≤ t := hη.le.trans hge
        dsimp [sf]; rw [hpf_one hge, mul_one, max_eq_left ht0, Real.mul_self_sqrt ht0]
    exact heq ▸ CStarAlgebra.cuntzSubequiv_star_mul_mul p (cfcₙ sf a)
  have hpa : CStarAlgebra.CuntzSubequiv p a := by
    let ψ : ℝ → ℝ := fun t ↦ pf t / Real.sqrt (max t (η / 2))
    have hden (t : ℝ) : 0 < max t (η / 2) := lt_of_lt_of_le (half_pos hη) (le_max_right _ _)
    have hψ_c : Continuous ψ := hpf_c.div
      (Real.continuous_sqrt.comp (continuous_id.max continuous_const))
      fun t ↦ (Real.sqrt_pos.mpr (hden t)).ne'
    have hψ0 : ψ 0 = 0 := by simp [ψ, hpf0]
    have hcsa : IsSelfAdjoint (cfcₙ ψ a) := .cfcₙ
    have heq : star (cfcₙ ψ a) * a * cfcₙ ψ a = p := by
      rw [hcsa.star_eq]; dsimp [p]
      have hid : a = cfcₙ (fun t : ℝ ↦ t) a := (cfcₙ_id' ℝ a ha_sa).symm
      calc cfcₙ ψ a * a * cfcₙ ψ a
          = cfcₙ ψ a * cfcₙ (fun t : ℝ ↦ t) a * cfcₙ ψ a := by nth_rw 2 [hid]
        _ = cfcₙ (fun t ↦ ψ t * t * ψ t) a := by
            rw [← cfcₙ_mul ψ (fun t : ℝ ↦ t) a hψ_c.continuousOn hψ0 continuousOn_id rfl,
              ← cfcₙ_mul (fun t ↦ ψ t * t) ψ a (hψ_c.mul continuous_id).continuousOn
                (by simp [hψ0]) hψ_c.continuousOn hψ0]
        _ = cfcₙ pf a := cfcₙ_congr fun t ht ↦ by
            rcases hgap t ht with rfl | hge
            · simp [hψ0, hpf0]
            · have ht_pos : 0 < t := lt_of_lt_of_le hη hge
              dsimp [ψ]; rw [hpf_one hge, max_eq_left (by linarith : η / 2 ≤ t)]
              field_simp [Real.sqrt_ne_zero'.mpr ht_pos]; exact (Real.sq_sqrt ht_pos.le).symm
    exact heq ▸ CStarAlgebra.cuntzSubequiv_star_mul_mul a (cfcₙ ψ a)
  exact ha.2 ⟨p, hp_proj, hap, hpa⟩

/-- For a contractive purely positive $a \in A_+$, any $\eta > 0$, and any continuous bump
$f : \mathbb{R} \to \mathbb{R}$ vanishing at $0$ and on $(\eta, 1)$ with $0 \le f \le 1$ on $[0, 1]$
and $f > 0$ on $(0, \min(\eta, 1))$, one has $f(a) \ne 0$ and $(a - \eta)_+ + f(a)
\precsim_{\mathrm{Cu}} a$. -/
theorem cfcₙ_ne_zero_and_cutDown_add_cuntzSubequiv_of_isPurelyPositive {a : A}
    (ha : IsPurelyPositive a) (ha1 : ‖a‖ ≤ 1) {η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf_c : Continuous f) (hf0 : f 0 = 0) (hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t)
    (hf_le_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ 1) (hf_zero : ∀ t ∈ Set.Ioo η 1, f t = 0)
    (hf_pos : ∀ t ∈ Set.Ioo 0 (min η 1), 0 < f t) :
    cfcₙ f a ≠ 0 ∧ CStarAlgebra.cutDown η a * cfcₙ f a = 0 ∧ ‖cfcₙ f a‖ ≤ 1 ∧
      CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown η a + cfcₙ f a) a := by
  have ha_sa : IsSelfAdjoint a := ha.nonneg.isSelfAdjoint
  have hspec_Icc : ∀ t ∈ quasispectrum ℝ a, t ∈ Set.Icc (0 : ℝ) 1 := fun t ht ↦ by
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha.nonneg t ht
    have hqn : t ≤ ‖a‖ := by
      simpa [Real.norm_of_nonneg ht0] using
        NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le a ht ha_sa
    exact ⟨ht0, hqn.trans ha1⟩
  have hfa_ne : cfcₙ f a ≠ 0 := fun h0 ↦ by
    obtain ⟨t₀, ht₀_sp, ht₀_mem⟩ :=
      quasispectrum_inter_Ioo_nonempty_of_isPurelyPositive ha (lt_min hη zero_lt_one)
    have hle := (norm_cfcₙ_le_iff f a 0 hf_c.continuousOn hf0 ha_sa).mp
      (by rw [h0, norm_zero]) t₀ ht₀_sp
    have hft₀ := hf_pos t₀ ht₀_mem; rw [Real.norm_of_nonneg hft₀.le] at hle; linarith
  have horth : CStarAlgebra.cutDown η a * cfcₙ f a = 0 := by
    by_cases hη1 : 1 ≤ η
    · rw [(CStarAlgebra.cutDown_eq_zero_iff ha.nonneg hη.le).mpr (ha1.trans hη1), zero_mul]
    · push Not at hη1
      have hf_Icc : ∀ t ∈ Set.Icc η 1, f t = 0 := by
        rw [← closure_Ioo hη1.ne]
        exact closure_minimal (fun t ht ↦ hf_zero t ht) (isClosed_eq hf_c continuous_const)
      rw [CStarAlgebra.cutDown_def,
        ← cfcₙ_mul (CStarAlgebra.cutFun η) f a (CStarAlgebra.continuous_cutFun η).continuousOn
          (CStarAlgebra.cutFun_zero_of_nonneg hη.le) hf_c.continuousOn hf0]
      have hcongr : cfcₙ (fun t ↦ CStarAlgebra.cutFun η t * f t) a = cfcₙ (0 : ℝ → ℝ) a :=
        cfcₙ_congr fun t ht ↦ by
          by_cases htη : t ≤ η
          · simp [CStarAlgebra.cutFun_apply, max_eq_right (by linarith : t - η ≤ 0)]
          · push Not at htη; simp [hf_Icc t ⟨htη.le, (hspec_Icc t ht).2⟩]
      rw [hcongr, cfcₙ_zero ℝ a]
  have hfa_norm : ‖cfcₙ f a‖ ≤ 1 := norm_cfcₙ_le fun t ht ↦ by
    rw [Real.norm_of_nonneg (hf_nn t (hspec_Icc t ht))]; exact hf_le_one t (hspec_Icc t ht)
  have hsum_cfc : CStarAlgebra.cutDown η a + cfcₙ f a =
      cfcₙ (fun t ↦ CStarAlgebra.cutFun η t + f t) a := by
    rw [CStarAlgebra.cutDown_def,
      cfcₙ_add (CStarAlgebra.cutFun η) f a (CStarAlgebra.continuous_cutFun η).continuousOn
        (CStarAlgebra.cutFun_zero_of_nonneg hη.le) hf_c.continuousOn hf0]
  exact ⟨hfa_ne, horth, hfa_norm, hsum_cfc ▸ cuntzSubequiv_cfcₙ_of_nonneg ha.nonneg
    ((CStarAlgebra.continuous_cutFun η).add hf_c)
    (by simp [CStarAlgebra.cutFun_zero_of_nonneg hη.le, hf0]) fun t ht ↦
      add_nonneg (CStarAlgebra.cutFun_nonneg η t) (hf_nn t (hspec_Icc t ht))⟩

/-- Orthogonal bump-element witness for any purely positive $a \in A_+$ and $\eta > 0$: there exists
$0 \le d \ne 0$ orthogonal to $(a - \eta)_+$ with $\langle (a - \eta)_+ \rangle + \langle d \rangle
\le \langle a \rangle$ in $\mathrm{W}(A)$. -/
theorem exists_pos_orthog_cutDown_of_isPurelyPositive {a : A} (ha : IsPurelyPositive a)
    {η : ℝ} (hη : 0 < η) :
    ∃ (d : A) (hd : 0 ≤ d), d ≠ 0 ∧
      CStarAlgebra.cutDown η a * d = 0 ∧ d * CStarAlgebra.cutDown η a = 0 ∧
      CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown η a + d) a ∧
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown η a) (CStarAlgebra.cutDown_nonneg η a) +
        CuntzSemigroup.ofLevelOne d hd ≤ CuntzSemigroup.ofLevelOne a ha.nonneg := by
  let f : ℝ → ℝ := fun t ↦ max (min t (η - t)) 0
  have hf_c : Continuous f :=
    (continuous_id.min (continuous_const.sub continuous_id)).max continuous_const
  have hf0 : f 0 = 0 := by simp [f]
  let d : A := cfcₙ f a
  have hd : 0 ≤ d := cfcₙ_nonneg fun _ _ ↦ le_max_right _ _
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    obtain ⟨t₀, ht₀_sp, ht₀_mem⟩ := quasispectrum_inter_Ioo_nonempty_of_isPurelyPositive ha hη
    have hle := (norm_cfcₙ_le_iff f a 0 hf_c.continuousOn hf0 ha.nonneg.isSelfAdjoint).mp
      (by rw [show cfcₙ f a = d from rfl, h0, norm_zero]) t₀ ht₀_sp
    have hpos : 0 < f t₀ := lt_max_of_lt_left (lt_min ht₀_mem.1 (by linarith [ht₀_mem.2]))
    rw [Real.norm_of_nonneg hpos.le] at hle; linarith
  have horth1 : CStarAlgebra.cutDown η a * d = 0 := by
    dsimp [d]; rw [CStarAlgebra.cutDown_def,
      ← cfcₙ_mul (CStarAlgebra.cutFun η) f a (CStarAlgebra.continuous_cutFun η).continuousOn
        (CStarAlgebra.cutFun_zero_of_nonneg hη.le) hf_c.continuousOn hf0]
    have hmul0 : (fun t ↦ CStarAlgebra.cutFun η t * f t) = 0 := funext fun t ↦ by
      by_cases ht : t ≤ η
      · simp [CStarAlgebra.cutFun_apply, max_eq_right (by linarith : t - η ≤ 0)]
      · push Not at ht
        simp [show f t = 0 from max_eq_right ((min_le_right _ _).trans (by linarith))]
    rw [hmul0, cfcₙ_zero ℝ a]
  have horth2 : d * CStarAlgebra.cutDown η a = 0 := by
    simpa only [star_mul, star_zero, hd.isSelfAdjoint.star_eq,
      (CStarAlgebra.cutDown_nonneg η a).isSelfAdjoint.star_eq] using congrArg star horth1
  have hsum_cfc : CStarAlgebra.cutDown η a + d =
      cfcₙ (fun t ↦ CStarAlgebra.cutFun η t + f t) a := by
    dsimp [d]; rw [CStarAlgebra.cutDown_def,
      cfcₙ_add (CStarAlgebra.cutFun η) f a (CStarAlgebra.continuous_cutFun η).continuousOn
        (CStarAlgebra.cutFun_zero_of_nonneg hη.le) hf_c.continuousOn hf0]
  have hcuntz : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown η a + d) a :=
    hsum_cfc ▸ cuntzSubequiv_cfcₙ_of_nonneg ha.nonneg ((CStarAlgebra.continuous_cutFun η).add hf_c)
      (by simp [CStarAlgebra.cutFun_zero_of_nonneg hη.le, hf0])
      fun t _ ↦ add_nonneg (CStarAlgebra.cutFun_nonneg η t) (le_max_right _ _)
  refine ⟨d, hd, hd_ne, horth1, horth2, hcuntz, ?_⟩
  rw [← CuntzSemigroup.ofLevelOne_add_eq_of_mul_eq_zero _ hd horth1]
  exact (CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff _ ha.nonneg).mpr hcuntz

end PurelyPositiveCalculus

/-! ### Part 2: Orthogonal Decomposition Defect and CP Pushforward of Diagonal Compressions -/

section CPPushforward

/-- Multiplicative defect bound for an orthogonal approximate decomposition $x \approx g_x + b_x$,
$y \approx g_y + b_y$, $x y \approx g_{xy} + b_{xy}$ with $g_x b_y = 0 = b_x g_y$. -/
theorem norm_orthog_decomp_mul_sub_le {A : Type*} [NonUnitalNormedRing A]
    {x y xy gx bx gy by_ gxy bxy : A} {ε : ℝ}
    (hx : ‖x - gx - bx‖ ≤ ε) (hy : ‖y - gy - by_‖ ≤ ε) (hxy : ‖xy - gxy - bxy‖ ≤ ε)
    (heq_xy : xy = x * y) (horth1 : gx * by_ = 0) (horth2 : bx * gy = 0) :
    ‖gxy - gx * gy‖ ≤ (‖x‖ + ‖gy + by_‖ + 1) * ε + ‖bxy - bx * by_‖ := by
  let rx := x - gx - bx; let ry := y - gy - by_; let rxy := xy - gxy - bxy
  have hx_eq : x = rx + (gx + bx) := by dsimp [rx]; abel
  have hy_eq : y = ry + (gy + by_) := by dsimp [ry]; abel
  have hprod : (gx + bx) * (gy + by_) = gx * gy + bx * by_ := by
    rw [add_mul, mul_add, mul_add, horth1, horth2, add_zero, zero_add]
  have hident : gxy - gx * gy = x * ry + rx * (gy + by_) - rxy - (bxy - bx * by_) := by
    have hmul_xy : x * y = x * ry + rx * (gy + by_) + (gx * gy + bx * by_) := by
      calc x * y = x * (ry + (gy + by_)) := by rw [← hy_eq]
        _ = x * ry + (rx + (gx + bx)) * (gy + by_) := by rw [mul_add, ← hx_eq]
        _ = x * ry + rx * (gy + by_) + (gx * gy + bx * by_) := by rw [add_mul, hprod, add_assoc]
    dsimp [rxy]; rw [heq_xy, hmul_xy]; abel
  rw [hident]
  calc ‖x * ry + rx * (gy + by_) - rxy - (bxy - bx * by_)‖
      ≤ ‖x‖ * ‖ry‖ + ‖rx‖ * ‖gy + by_‖ + ‖rxy‖ + ‖bxy - bx * by_‖ :=
        (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) le_rfl)) le_rfl)
    _ ≤ ‖x‖ * ε + ε * ‖gy + by_‖ + ε + ‖bxy - bx * by_‖ := by
        linarith [mul_le_mul_of_nonneg_left hy (norm_nonneg x),
          mul_le_mul_of_nonneg_right hx (norm_nonneg (gy + by_)), hxy]
    _ = (‖x‖ + ‖gy + by_‖ + 1) * ε + ‖bxy - bx * by_‖ := by ring

section UnitalCPPush
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma cp_map_star (φ : A →CP B) (x : A) : φ (star x) = star (φ x) :=
  LinearMap.map_star_of_cstarMatrix_fin_two φ.toLinearMap
    (CompletelyPositiveMapClass.map_cstarMatrix_nonneg' φ 2) x

private lemma norm_diag_push_sub_lt {r s : ℕ}
    (φ : A →CP B) (hφc : IsContractiveCP φ) (V : CStarMatrix (Fin r) (Fin s) A)
    {g : Fin r → A} {f : Fin s → A} {δ η : ℝ}
    (hcomp : ‖V * CStarMatrix.ofMatrix (Matrix.diagonal f) * V.conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal g)‖ < δ)
    (hmul1 : ∀ i j, ‖φ (V i j * f j) - φ (V i j) * φ (f j)‖ ≤ η)
    (hmul2 : ∀ i i' j, ‖φ ((V i j * f j) * star (V i' j)) -
      φ (V i j * f j) * φ (star (V i' j))‖ ≤ η)
    (hη_small : (r : ℝ) ^ 2 * (s : ℝ) * (‖V‖ + 1) * η ≤ δ) :
    ‖CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ φ (g i)) -
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ φ (V i j)) *
        CStarMatrix.ofMatrix (Matrix.diagonal fun j ↦ φ (f j)) *
        (CStarMatrix.ofMatrix (Matrix.of fun i j ↦ φ (V i j))).conjTranspose‖ < 2 * δ := by
  let V_B : CStarMatrix (Fin r) (Fin s) B := CStarMatrix.ofMatrix (Matrix.of fun i j ↦ φ (V i j))
  let Dg_B : CStarMatrix (Fin r) (Fin r) B := CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ φ (g i))
  let Df_B : CStarMatrix (Fin s) (Fin s) B := CStarMatrix.ofMatrix (Matrix.diagonal fun j ↦ φ (f j))
  let M_A := V * CStarMatrix.ofMatrix (Matrix.diagonal f) * V.conjTranspose
  let Diff := M_A.map φ - V_B * Df_B * V_B.conjTranspose
  have hentry (i i' : Fin r) : ‖Diff i i'‖ ≤ (s : ℝ) * ((‖V‖ + 1) * η) := by
    have hij : Diff i i' = ∑ j : Fin s, (φ ((V i j * f j) * star (V i' j)) -
        φ (V i j) * φ (f j) * φ (star (V i' j))) := by
      simp only [Diff, M_A, V_B, Df_B, CStarMatrix.sub_apply, CStarMatrix.map_apply,
        CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply,
        Matrix.of_apply, Matrix.diagonal_apply]
      have h1 : (∑ k : Fin s, (∑ l : Fin s, V i l * if l = k then f l else 0) * star (V i' k)) =
          ∑ j : Fin s, (V i j * f j) * star (V i' j) := Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (by simp)]; simp
      have h2 : (∑ k : Fin s, (∑ l : Fin s, φ (V i l) * if l = k then φ (f l) else 0) *
          star (φ (V i' k))) = ∑ j : Fin s, φ (V i j) * φ (f j) * φ (star (V i' j)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (by simp)]; simp [cp_map_star]
      rw [h1, h2, map_sum, Finset.sum_sub_distrib]
    rw [hij]
    calc ‖∑ j : Fin s, (φ ((V i j * f j) * star (V i' j)) -
            φ (V i j) * φ (f j) * φ (star (V i' j)))‖
        ≤ ∑ j : Fin s, ‖φ ((V i j * f j) * star (V i' j)) -
            φ (V i j) * φ (f j) * φ (star (V i' j))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin s, (‖V‖ + 1) * η := Finset.sum_le_sum fun j _ ↦ by
            have hnv : ‖φ (star (V i' j))‖ ≤ ‖V‖ := (isContractiveCP_iff.mp hφc _).trans
              ((norm_star _).trans_le (CStarMatrix.norm_entry_le_norm (M := V) (i := i') (j := j)))
            have hη0 : 0 ≤ η := (norm_nonneg _).trans (hmul1 i j)
            rw [show φ ((V i j * f j) * star (V i' j)) -
                φ (V i j) * φ (f j) * φ (star (V i' j)) =
              (φ ((V i j * f j) * star (V i' j)) - φ (V i j * f j) * φ (star (V i' j))) +
              (φ (V i j * f j) - φ (V i j) * φ (f j)) * φ (star (V i' j)) by
              rw [sub_mul, sub_add_sub_cancel]]
            exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))).trans
              ((add_le_add (hmul2 i i' j) (mul_le_mul (hmul1 i j) hnv (norm_nonneg _) hη0)).trans_eq
                (by ring))
      _ = (s : ℝ) * ((‖V‖ + 1) * η) := by simp
  have hΔ1 : ‖Diff‖ ≤ δ := ((norm_cstarMatrix_rect_le_sum_entry _).trans
    ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' _ ↦ hentry i i').trans_eq
      (by simp [sq]; ring))).trans hη_small
  have hΔ2 : ‖M_A.map φ - Dg_B‖ < δ := by
    rw [show M_A.map φ - Dg_B = (M_A - CStarMatrix.ofMatrix (Matrix.diagonal g)).map φ by
      ext i i'; by_cases hii : i = i' <;> simp [Dg_B, hii]]
    exact (hφc.norm_map_cstarMatrix_le r _).trans_lt hcomp
  rw [show Dg_B - V_B * Df_B * V_B.conjTranspose = -(M_A.map φ - Dg_B) + Diff by dsimp [Diff]; abel]
  have htri : ‖-(M_A.map φ - Dg_B) + Diff‖ ≤ ‖M_A.map φ - Dg_B‖ + ‖Diff‖ := by
    simpa only [norm_neg] using norm_add_le (-(M_A.map φ - Dg_B)) Diff
  exact (htri.trans_lt (add_lt_add_of_lt_of_le hΔ2 hΔ1)).trans_eq (two_mul δ).symm

/-- Pushforward of a rectangular diagonal Cuntz compression along a contractive CP map
$\varphi : A \to_{\mathrm{CP}} B$ with bounded multiplicative defect. -/
theorem sum_ofLevelOne_cutDown_map_le_of_diag_compression {r s : ℕ}
    (φ : A →CP B) (hφc : IsContractiveCP φ) (V : CStarMatrix (Fin r) (Fin s) A)
    {g : Fin r → A} (hg : ∀ i, 0 ≤ g i) {f : Fin s → A} (hf : ∀ j, 0 ≤ f j)
    {δ η : ℝ} (hδ : 0 < δ)
    (hcomp : ‖V * CStarMatrix.ofMatrix (Matrix.diagonal f) * V.conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal g)‖ < δ)
    (hmul1 : ∀ i j, ‖φ (V i j * f j) - φ (V i j) * φ (f j)‖ ≤ η)
    (hmul2 : ∀ i i' j, ‖φ ((V i j * f j) * star (V i' j)) -
      φ (V i j * f j) * φ (star (V i' j))‖ ≤ η)
    (hη_small : (r : ℝ) ^ 2 * (s : ℝ) * (‖V‖ + 1) * η ≤ δ) :
    ∑ i : Fin r, CuntzSemigroup.ofLevelOne
        (CStarAlgebra.cutDown (2 * δ) (φ (g i)))
        (CStarAlgebra.cutDown_nonneg (2 * δ) (φ (g i))) ≤
      ∑ j : Fin s, CuntzSemigroup.ofLevelOne (φ (f j)) (map_nonneg φ (hf j)) := by
  let V_B : CStarMatrix (Fin r) (Fin s) B := CStarMatrix.ofMatrix (Matrix.of fun i j ↦ φ (V i j))
  let Df_B : CStarMatrix (Fin s) (Fin s) B := CStarMatrix.ofMatrix (Matrix.diagonal fun j ↦ φ (f j))
  have hVDV_nn : 0 ≤ V_B * Df_B * V_B.conjTranspose := cstarMatrix_conjugate_nonneg
    (MatrixPositive.nonneg_ofMatrix_diagonal fun j ↦ map_nonneg φ (hf j)) V_B
  have hsub : CStarAlgebra.CuntzSubequiv
      (CStarAlgebra.cutDown (2 * δ) (CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ φ (g i))))
      (V_B * Df_B * V_B.conjTranspose) :=
    cuntzSubequiv_cutDown_of_norm_sub_lt
      (MatrixPositive.nonneg_ofMatrix_diagonal fun i ↦ map_nonneg φ (hg i)) hVDV_nn (by positivity)
      (norm_diag_push_sub_lt φ hφc V hcomp hmul1 hmul2 hη_small)
  rw [cutDown_ofMatrix_diagonal (fun i ↦ φ (g i)) (fun i ↦ map_nonneg φ (hg i))
    (by positivity)] at hsub
  rw [CuntzSemigroup.sum_ofLevelOne, CuntzSemigroup.sum_ofLevelOne]
  refine ((CuntzSemigroup.ofMatrixPos_le_ofMatrixPos_iff _ hVDV_nn).mpr hsub).trans ?_
  rw [CuntzSemigroup.ofMatrixPos_def, CuntzSemigroup.ofMatrixPos_def, CuntzSemigroup.mk_le_mk_iff]
  intro ε hε; refine ⟨V_B, ?_⟩
  change ‖V_B * Df_B * V_B.conjTranspose - V_B * Df_B * V_B.conjTranspose‖ < ε
  rw [sub_self, norm_zero]; exact hε

/-- Variant of `sum_ofLevelOne_cutDown_map_le_of_diag_compression` simultaneously cutting down the
target diagonal entries $\varphi(f_j)$ by $\theta \ge 0$. -/
theorem sum_ofLevelOne_cutDown_map_le_sum_cutDown_of_diag_compression {r s : ℕ}
    (φ : A →CP B) (hφc : IsContractiveCP φ) (V : CStarMatrix (Fin r) (Fin s) A)
    {g : Fin r → A} (hg : ∀ i, 0 ≤ g i) {f : Fin s → A} (hf : ∀ j, 0 ≤ f j)
    {δ η θ : ℝ} (hδ : 0 < δ) (hθ : 0 ≤ θ)
    (hcomp : ‖V * CStarMatrix.ofMatrix (Matrix.diagonal f) * V.conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal g)‖ < δ)
    (hmul1 : ∀ i j, ‖φ (V i j * f j) - φ (V i j) * φ (f j)‖ ≤ η)
    (hmul2 : ∀ i i' j, ‖φ ((V i j * f j) * star (V i' j)) -
      φ (V i j * f j) * φ (star (V i' j))‖ ≤ η)
    (hη_small : (r : ℝ) ^ 2 * (s : ℝ) * (‖V‖ + 1) * η ≤ δ)
    (hθ_small : ((r : ℝ) * (s : ℝ) * ‖V‖) ^ 2 * (s : ℝ) * θ ≤ δ) :
    ∑ i : Fin r, CuntzSemigroup.ofLevelOne
        (CStarAlgebra.cutDown (3 * δ) (φ (g i)))
        (CStarAlgebra.cutDown_nonneg (3 * δ) (φ (g i))) ≤
      ∑ j : Fin s, CuntzSemigroup.ofLevelOne
        (CStarAlgebra.cutDown θ (φ (f j)))
        (CStarAlgebra.cutDown_nonneg θ (φ (f j))) := by
  let V_B : CStarMatrix (Fin r) (Fin s) B := CStarMatrix.ofMatrix (Matrix.of fun i j ↦ φ (V i j))
  let Dg_B : CStarMatrix (Fin r) (Fin r) B := CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ φ (g i))
  let Df_B : CStarMatrix (Fin s) (Fin s) B := CStarMatrix.ofMatrix (Matrix.diagonal fun j ↦ φ (f j))
  let Dfc_B : CStarMatrix (Fin s) (Fin s) B :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun j ↦ CStarAlgebra.cutDown θ (φ (f j)))
  have hVB_norm : ‖V_B‖ ≤ (r : ℝ) * (s : ℝ) * ‖V‖ :=
    (norm_cstarMatrix_rect_le_sum_entry _).trans
      ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        (isContractiveCP_iff.mp hφc (V i j)).trans CStarMatrix.norm_entry_le_norm).trans_eq
          (by rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]; ring))
  have hDf_diff : ‖Df_B - Dfc_B‖ ≤ (s : ℝ) * θ := by
    refine (norm_cstarMatrix_rect_le_sum_entry _).trans ?_
    have hdiag : (∑ j : Fin s, ∑ j' : Fin s, ‖(Df_B - Dfc_B) j j'‖) =
        ∑ j : Fin s, ‖CStarAlgebra.cutDown θ (φ (f j)) - φ (f j)‖ :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_eq_single j (fun j' _ hjj ↦ by simp [Df_B, Dfc_B, hjj.symm]) (by simp)]
        simp [Df_B, Dfc_B, norm_sub_rev]
    rw [hdiag]; exact (Finset.sum_le_sum fun j _ ↦
      CStarAlgebra.norm_cutDown_sub_self_le (map_nonneg φ (hf j)) hθ).trans_eq (by simp)
  have hΔ3 : ‖V_B * Df_B * V_B.conjTranspose - V_B * Dfc_B * V_B.conjTranspose‖ ≤ δ := by
    rw [show V_B * Df_B * V_B.conjTranspose - V_B * Dfc_B * V_B.conjTranspose =
      V_B * (Df_B - Dfc_B) * V_B.conjTranspose by
        ext i j; simp [CStarMatrix.sub_apply, CStarMatrix.mul_apply, mul_sub, sub_mul]]
    calc ‖V_B * (Df_B - Dfc_B) * V_B.conjTranspose‖
        ≤ ‖V_B‖ * ‖Df_B - Dfc_B‖ * ‖V_B.conjTranspose‖ :=
          (CStarMatrix.norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (CStarMatrix.norm_mul_le _ _)
              (norm_nonneg V_B.conjTranspose))
      _ = ‖V_B‖ ^ 2 * ‖Df_B - Dfc_B‖ := by rw [CStarMatrix.norm_conjTranspose]; ring
      _ ≤ ((r : ℝ) * (s : ℝ) * ‖V‖) ^ 2 * ((s : ℝ) * θ) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg V_B) hVB_norm 2) hDf_diff
            (norm_nonneg _) (sq_nonneg _)
      _ ≤ δ := by linarith
  have hVDfc_nn : 0 ≤ V_B * Dfc_B * V_B.conjTranspose := cstarMatrix_conjugate_nonneg
    (MatrixPositive.nonneg_ofMatrix_diagonal fun j ↦ CStarAlgebra.cutDown_nonneg θ (φ (f j))) V_B
  have htot : ‖Dg_B - V_B * Dfc_B * V_B.conjTranspose‖ < 3 * δ := by
    rw [show Dg_B - V_B * Dfc_B * V_B.conjTranspose =
      (Dg_B - V_B * Df_B * V_B.conjTranspose) +
      (V_B * Df_B * V_B.conjTranspose - V_B * Dfc_B * V_B.conjTranspose) by abel]
    exact ((norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le
      (norm_diag_push_sub_lt φ hφc V hcomp hmul1 hmul2 hη_small) hΔ3)).trans_eq (by ring)
  have hsub : CStarAlgebra.CuntzSubequiv
      (CStarAlgebra.cutDown (3 * δ) (CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ φ (g i))))
      (V_B * Dfc_B * V_B.conjTranspose) :=
    cuntzSubequiv_cutDown_of_norm_sub_lt
      (MatrixPositive.nonneg_ofMatrix_diagonal fun i ↦ map_nonneg φ (hg i)) hVDfc_nn
      (by positivity) htot
  rw [cutDown_ofMatrix_diagonal (fun i ↦ φ (g i)) (fun i ↦ map_nonneg φ (hg i))
    (by positivity)] at hsub
  rw [CuntzSemigroup.sum_ofLevelOne, CuntzSemigroup.sum_ofLevelOne]
  refine ((CuntzSemigroup.ofMatrixPos_le_ofMatrixPos_iff _ hVDfc_nn).mpr hsub).trans ?_
  rw [CuntzSemigroup.ofMatrixPos_def, CuntzSemigroup.ofMatrixPos_def, CuntzSemigroup.mk_le_mk_iff]
  intro ε hε; refine ⟨V_B, ?_⟩
  change ‖V_B * Dfc_B * V_B.conjTranspose - V_B * Dfc_B * V_B.conjTranspose‖ < ε
  rw [sub_self, norm_zero]; exact hε

end UnitalCPPush
end CPPushforward

end Papers.arxiv_2101_09881
