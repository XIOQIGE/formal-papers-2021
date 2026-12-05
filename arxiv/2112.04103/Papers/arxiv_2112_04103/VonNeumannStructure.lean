module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongfang Zhang and Changjing Li, "Nonlinear mixed Jordan triple *-derivations on *-algebras",
arXiv:2112.04103, https://arxiv.org/abs/2112.04103. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.OperatorAlgebraClassification.AbelianCorner
public import PaperLib.RingTheory.TwoSidedIdeal.Prime

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection

/-!
# Von Neumann Algebra Projection Structure and Primality of Factors

This module establishes the von Neumann algebraic structural ingredients used in the corollaries on
nonlinear mixed Jordan triple $*$-derivations on von Neumann algebras with no central summands of
type $\mathrm{I}_1$ and on factor von Neumann algebras of complex dimension at least $2$:

* the predicate `VonNeumannAlgebra.HasNoTypeIOneCentralSummand` asserting that no nonzero central
  $*$-projection of $M$ is an abelian projection, together with its central-corner non-commutativity
  characterization;
* general central-support annihilation
  `mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero_general` for arbitrary elements
  $x, e \in M$;
* existence of a nontrivial $*$-projection $p \in M$ satisfying both two-sided annihilation
  implications ($\forall a \in M,\, x a p = 0 \implies x = 0$ and
  $\forall a \in M,\, x a (1 - p) = 0 \implies x = 0$) in any nontrivial von Neumann algebra
  without central summands of type $\mathrm{I}_1$;
* primality (`IsPrimeRing M`) of any nontrivial factor von Neumann algebra, and existence of a
  nontrivial $*$-projection in any factor von Neumann algebra with
  $2 \le \mathrm{rank}_{\mathbb{C}} M$;
* concrete positive and negative witnesses on $\mathcal{B}(\mathbb{C}^2)$ and the diagonal algebra
  $\mathbb{C} \oplus \mathbb{C}$ on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `VonNeumannAlgebra.HasNoTypeIOneCentralSummand`,
  `VonNeumannAlgebra.hasNoTypeIOneCentralSummand_def`,
  `VonNeumannAlgebra.hasNoTypeIOneCentralSummand_iff`,
  `VonNeumannAlgebra.hasNoTypeIOneCentralSummand_iff_forall_central_not_commute`: absence of
  nonzero central abelian $*$-projections and its non-commuting central-corner reformulation.
* `VonNeumannAlgebra.mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero_general`: if
  $x a e = 0$ for all $a \in M$, then $x \, z(e) = 0$.
* `VonNeumannAlgebra.exists_proj_fulfilling_annihilation_of_hasNoTypeIOneCentralSummand`: in a
  nontrivial von Neumann algebra with no central summands of type $\mathrm{I}_1$, there exists a
  nontrivial $*$-projection $p \notin \{0, 1\}$ with full central support for both $p$ and $1 - p$.
* `VonNeumannAlgebra.isPrimeRing_of_isFactor`: every nontrivial factor von Neumann algebra is a
  prime ring.
* `VonNeumannAlgebra.hasNoTypeIOneCentralSummand_of_isFactor`,
  `VonNeumannAlgebra.exists_nontrivial_starProjection_of_isFactor`: every factor von Neumann
  algebra with $2 \le \mathrm{rank}_{\mathbb{C}} M$ has no central summands of type $\mathrm{I}_1$
  and admits a $*$-projection $p \notin \{0, 1\}$.
* `VonNeumannAlgebra.hasNoTypeIOneCentralSummand_top_fin_two`,
  `VonNeumannAlgebra.not_hasNoTypeIOneCentralSummand_diag`: concrete witnesses on
  `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

* `main.tex`, Section 3 (lines 446--462): structural properties of
  von Neumann algebras with no central summands of type $\mathrm{I}_1$ (existence of a nontrivial
  projection fulfilling the two-sided annihilation conditions) and of factor von Neumann algebras
  with $\dim M \ge 2$ (primality and existence of a nontrivial projection).

* On the zero Hilbert space $H = \{0\}$, $M = \{0\}$ vacuously has no nonzero central
  $*$-projections while $0 = 1$ precludes a nontrivial projection $p \notin \{0, 1\}$, so the
  projection-existence and factor-primality helpers assume `[Nontrivial M]` (while on subsingleton
  algebras every self-map is trivially an additive $*$-derivation).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace
open TauCeti

namespace VonNeumannAlgebra

section Structure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Absence of Central Summands of Type $\mathrm{I}_1$ -/

/-- A concrete von Neumann algebra $M$ has **no central summands of type $\mathrm{I}_1$** if no
nonzero central $*$-projection $z \in M$ is an abelian projection. -/
def HasNoTypeIOneCentralSummand (M : VonNeumannAlgebra H) : Prop :=
  ∀ z : M, StarProjection.IsCentralStarProjection z → z ≠ 0 → ¬ StarProjection.IsAbelianProjection z

/-- Definitional unfolding of `VonNeumannAlgebra.HasNoTypeIOneCentralSummand`. -/
theorem hasNoTypeIOneCentralSummand_def (M : VonNeumannAlgebra H) :
    M.HasNoTypeIOneCentralSummand =
      (∀ z : M, StarProjection.IsCentralStarProjection z → z ≠ 0 →
        ¬ StarProjection.IsAbelianProjection z) :=
  rfl

@[simp, grind =]
theorem hasNoTypeIOneCentralSummand_iff {M : VonNeumannAlgebra H} :
    M.HasNoTypeIOneCentralSummand ↔
      ∀ z : M, StarProjection.IsCentralStarProjection z → z ≠ 0 →
        ¬ StarProjection.IsAbelianProjection z :=
  Iff.rfl

/-- A concrete von Neumann algebra $M$ has no central summands of type $\mathrm{I}_1$ if and only
if for every nonzero central $*$-projection $z \in M$, the central corner $z M$ is
non-commutative: there exist $x, y \in M$ such that $(z x)(z y) \ne (z y)(z x)$. -/
theorem hasNoTypeIOneCentralSummand_iff_forall_central_not_commute {M : VonNeumannAlgebra H} :
    M.HasNoTypeIOneCentralSummand ↔
      ∀ z : M, StarProjection.IsCentralStarProjection z → z ≠ 0 →
        ∃ x y : M, (z * x) * (z * y) ≠ (z * y) * (z * x) := by
  rw [hasNoTypeIOneCentralSummand_iff]
  refine ⟨fun h z hz hz0 ↦ ?_, fun h z hz hz0 hab ↦ ?_⟩
  · have hnab := h z hz hz0
    rw [StarProjection.isAbelianProjection_iff] at hnab
    push Not at hnab
    obtain ⟨x, y, hxy⟩ := hnab hz.isStarProjection
    refine ⟨x, y, fun heq ↦ hxy ?_⟩
    have hzx : z * x * z = z * x := by
      rw [mul_assoc, hz.mul_comm x, ← mul_assoc, hz.isStarProjection.isIdempotentElem.eq]
    have hzy : z * y * z = z * y := by
      rw [mul_assoc, hz.mul_comm y, ← mul_assoc, hz.isStarProjection.isIdempotentElem.eq]
    rwa [hzx, hzy]
  · obtain ⟨x, y, hxy⟩ := h z hz hz0
    apply hxy
    have hzx : z * x = z * x * z := by
      rw [mul_assoc, hz.mul_comm x, ← mul_assoc, hz.isStarProjection.isIdempotentElem.eq]
    have hzy : z * y = z * y * z := by
      rw [mul_assoc, hz.mul_comm y, ← mul_assoc, hz.isStarProjection.isIdempotentElem.eq]
    rw [hzx, hzy]
    exact hab.corner_mul_comm x y

/-! ### General Central-Support Annihilation -/

/-- For any elements $x, e \in M$ of a concrete von Neumann algebra $M$, if $x a e = 0$ for all
$a \in M$, then $x \, \mathrm{centralSupport}(M, e) = 0$. -/
theorem mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero_general {M : VonNeumannAlgebra H}
    {x e : M} (hzero : ∀ a : M, x * a * e = 0) :
    x * centralSupport M e = 0 := by
  let q : M := ⟨x.1.kerᗮ.starProjection, M.starProjection_ker_orthogonal_mem x.2⟩
  have hq : IsStarProjection q :=
    ⟨Subtype.ext isStarProjection_starProjection.isIdempotentElem.eq,
      Subtype.ext isStarProjection_starProjection.isSelfAdjoint.star_eq⟩
  have hxq : x * q = x := by
    apply Subtype.ext
    ext v
    change x.1 (x.1.kerᗮ.starProjection v) = x.1 v
    have hmem : v - x.1.kerᗮ.starProjection v ∈ x.1.ker := by
      have horth : v - x.1.kerᗮ.starProjection v ∈ x.1.kerᗮᗮ :=
        x.1.kerᗮ.sub_starProjection_mem_orthogonal v
      rwa [Submodule.orthogonal_orthogonal_eq_closure,
        x.1.isClosed_ker.submodule_topologicalClosure_eq] at horth
    have hsub : x.1 (v - x.1.kerᗮ.starProjection v) = 0 := hmem
    rwa [map_sub, sub_eq_zero, eq_comm] at hsub
  have hq_zero : ∀ a : M, q * a * e = 0 := fun a ↦ by
    apply Subtype.ext
    ext v
    change x.1.kerᗮ.starProjection (a.1 (e.1 v)) = 0
    rw [Submodule.starProjection_apply_eq_zero_iff]
    refine Submodule.le_orthogonal_orthogonal _ ?_
    change x.1 (a.1 (e.1 v)) = 0
    have hae : (x * a * e).1 v = 0 := by rw [hzero a]; rfl
    exact hae
  have hqc : q * centralSupport M e = 0 :=
    mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero M hq hq_zero
  rw [← hxq, mul_assoc, hqc, mul_zero]

/-! ### Halving/Annihilation Projection in Algebras Without Type $\mathrm{I}_1$ Summands -/

private lemma isCentralStarProjection_one_sub_local {M : VonNeumannAlgebra H} {z : M}
    (hz : StarProjection.IsCentralStarProjection z) :
    StarProjection.IsCentralStarProjection (1 - z) :=
  ⟨hz.isStarProjection.one_sub, fun a ↦ by
    rw [sub_mul, mul_sub, one_mul, mul_one, hz.mul_comm a]⟩

private lemma mul_eq_zero_of_projLe_of_mul_eq_zero {M : VonNeumannAlgebra H} {a b P R : M}
    (hb : IsStarProjection b) (hR : IsStarProjection R)
    (haP : StarProjection.ProjLe a P) (hbR : StarProjection.ProjLe b R) (hPR : P * R = 0) :
    a * b = 0 := by
  calc a * b = (a * P) * (R * b) := by rw [haP.mul_eq, hbR.mul_eq_right hb hR]
    _ = a * (P * R) * b := by simp only [mul_assoc]
    _ = 0 := by rw [hPR, mul_zero, zero_mul]

private lemma eq_zero_of_subequiv_orthog {M : VonNeumannAlgebra H} {r e f z : M}
    (hno_pi : ∀ u : M, IsPartialIsometry u → StarProjection.ProjLe (star u * u) r →
      StarProjection.ProjLe (u * star u) r → (star u * u) * (u * star u) = 0 → u = 0)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (her : StarProjection.ProjLe e r) (hfr : StarProjection.ProjLe f r)
    (hef : e * f = 0) (hz : StarProjection.IsCentralStarProjection z)
    (hsub : StarProjection.MurrayVonNeumannSubequiv (z * e) (z * f)) :
    z * e = 0 := by
  obtain ⟨q, hq, hq_zf, heqv⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
  have hze : IsStarProjection (z * e) := hz.isStarProjection_mul he
  let u : M := heqv.normalizedWitness
  have hu_pi : IsPartialIsometry u := heqv.isPartialIsometry_normalizedWitness hze hq
  have hu_src : star u * u = z * e := heqv.star_normalizedWitness_mul_self hze hq
  have hu_rng : u * star u = q := heqv.normalizedWitness_mul_star_self hze hq
  have hze_le_e : StarProjection.ProjLe (z * e) e := by
    rw [StarProjection.projLe_iff, mul_assoc, he.isIdempotentElem.eq]
  have hzf_le_f : StarProjection.ProjLe (z * f) f := by
    rw [StarProjection.projLe_iff, mul_assoc, hf.isIdempotentElem.eq]
  have hq_le_f : StarProjection.ProjLe q f := hq_zf.trans hzf_le_f
  have horth : (star u * u) * (u * star u) = 0 := by
    rw [hu_src, hu_rng]
    exact mul_eq_zero_of_projLe_of_mul_eq_zero hq hf hze_le_e hq_le_f hef
  have hu0 : u = 0 := hno_pi u hu_pi
    (hu_src ▸ hze_le_e.trans her) (hu_rng ▸ hq_le_f.trans hfr) horth
  rw [← hu_src, hu0, mul_zero]

private lemma commute_pos_corner_of_forall_proj {M : VonNeumannAlgebra H} {r b y : M}
    (hr : IsStarProjection r)
    (hcomm_proj : ∀ e : M, IsStarProjection e → StarProjection.ProjLe e r → Commute b e)
    (hy : 0 ≤ y) (hry : r * y * r = y) :
    Commute b y := by
  rw [commute_iff_eq]
  by_contra hne
  let err : ℝ := ‖b * y - y * b‖
  have herr : 0 < err := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * ‖b‖ + 1) * ‖y‖ / err)
  have hn_pos : 0 < n + 1 := Nat.succ_pos n
  obtain ⟨he_le_r, hlow, hup⟩ := layer_cake_bounds hr hy hry hn_pos
  let δ : ℝ := ‖y‖ / (n + 1 : ℕ)
  have hδ_nn : 0 ≤ δ := div_nonneg (norm_nonneg y) (Nat.cast_nonneg _)
  let a : M := (δ : ℂ) • ∑ k : Fin (n + 1), spectralProjGt y hy (((k : ℕ) + 1 : ℝ) * δ)
  have h0_le : 0 ≤ y - a := sub_nonneg.mpr hlow
  have hr_le_one : r ≤ (1 : M) := sub_nonneg.mp hr.one_sub.nonneg
  have hδr_le : (δ : ℂ) • r ≤ (δ : ℂ) • (1 : M) := by
    rw [← sub_nonneg, ← smul_sub]
    exact smul_nonneg (Complex.zero_le_real.mpr hδ_nn) (sub_nonneg.mpr hr_le_one)
  have hle_δ : y - a ≤ (δ : ℂ) • (1 : M) :=
    sub_le_iff_le_add.mpr (hup.trans (add_le_add_left hδr_le a))
  have hnorm_ya : ‖y - a‖ ≤ δ := by
    refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle_δ h0_le).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_nn]
    exact mul_le_of_le_one_right hδ_nn (by
      by_cases hnt : Nontrivial M
      · simp
      · rw [(not_nontrivial_iff_subsingleton.mp hnt).elim (1 : M) 0, norm_zero]
        exact zero_le_one)
  have hcomm_a : Commute b a :=
    (Commute.sum_right Finset.univ _ b fun k _ ↦
      hcomm_proj _ (isStarProjection_spectralProjGt y hy _) (he_le_r k)).smul_right (δ : ℂ)
  have hdiff : b * y - y * b = b * (y - a) - (y - a) * b := by
    rw [mul_sub, sub_mul, hcomm_a.eq]; abel
  have hbound : err ≤ 2 * ‖b‖ * δ := by
    change ‖b * y - y * b‖ ≤ 2 * ‖b‖ * δ
    rw [hdiff]
    calc ‖b * (y - a) - (y - a) * b‖
        ≤ ‖b * (y - a)‖ + ‖(y - a) * b‖ := norm_sub_le _ _
      _ ≤ ‖b‖ * ‖y - a‖ + ‖y - a‖ * ‖b‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖b‖ * ‖y - a‖ := by ring
      _ ≤ 2 * ‖b‖ * δ := by gcongr
  have hlt : 2 * ‖b‖ * δ < err := by
    have hn1 : (2 * ‖b‖ + 1) * ‖y‖ / err < (n + 1 : ℕ) := by push_cast; linarith
    have hmul : (2 * ‖b‖ + 1) * ‖y‖ < (n + 1 : ℕ) * err := (div_lt_iff₀ herr).mp hn1
    have hδ_eq : δ = ‖y‖ / (n + 1 : ℕ) := rfl
    have hdiv : (2 * ‖b‖ + 1) * δ < err := by
      rw [hδ_eq, mul_div_assoc', div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
      linarith
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * ‖b‖ ≤ 2 * ‖b‖ + 1) hδ_nn]
  linarith

private lemma isAbelianProjection_of_no_orthog_partialIsometry {M : VonNeumannAlgebra H} {r : M}
    (hr : IsStarProjection r)
    (hno_pi : ∀ u : M, IsPartialIsometry u → StarProjection.ProjLe (star u * u) r →
      StarProjection.ProjLe (u * star u) r → (star u * u) * (u * star u) = 0 → u = 0) :
    StarProjection.IsAbelianProjection r := by
  have hcentral_cut : ∀ e : M, IsStarProjection e → StarProjection.ProjLe e r →
      ∃ z' : M, StarProjection.IsCentralStarProjection z' ∧ e = z' * r := fun e he her ↦ by
    let f : M := r - e
    have hf : IsStarProjection f := her.isStarProjection_sub he hr
    have hfr : StarProjection.ProjLe f r := by
      rw [StarProjection.projLe_iff, sub_mul, hr.isIdempotentElem.eq, her.mul_eq]
    have hef : e * f = 0 := her.mul_sub he
    have hfe : f * e = 0 := StarProjection.mul_eq_zero_symm_of_isStarProjection he hf hef
    obtain ⟨z, hz, hsub1, hsub2⟩ := generalized_projection_comparison M he hf
    have h1z : StarProjection.IsCentralStarProjection (1 - z) :=
      isCentralStarProjection_one_sub_local hz
    have hze0 : z * e = 0 := eq_zero_of_subequiv_orthog hno_pi he hf her hfr hef hz hsub1
    have h1zf0 : (1 - z) * f = 0 := eq_zero_of_subequiv_orthog hno_pi hf he hfr her hfe h1z hsub2
    refine ⟨1 - z, h1z, ?_⟩
    have h1ze : (1 - z) * e = e := by rw [sub_mul, one_mul, hze0, sub_zero]
    have hsub_eq : (1 - z) * r - e = 0 := by
      calc (1 - z) * r - e = (1 - z) * r - (1 - z) * e := by rw [h1ze]
        _ = (1 - z) * f := (mul_sub (1 - z) r e).symm
        _ = 0 := h1zf0
    exact (sub_eq_zero.mp hsub_eq).symm
  have hcomm_proj : ∀ (b e : M), IsStarProjection e → StarProjection.ProjLe e r →
      Commute (r * b * r) e := fun b e he her ↦ by
    obtain ⟨z', hz', rfl⟩ := hcentral_cut e he her
    rw [commute_iff_eq]
    calc (r * b * r) * (z' * r)
        = ((r * b * r) * r) * z' := by rw [← hz'.mul_comm r]; simp only [mul_assoc]
      _ = z' * (r * b * r) := by
          rw [mul_assoc (r * b) r r, hr.isIdempotentElem.eq, hz'.mul_comm (r * b * r)]
      _ = (z' * r) * (r * b * r) := by
          rw [mul_assoc z' r (r * b * r), ← mul_assoc r (r * b) r, ← mul_assoc r r b,
            hr.isIdempotentElem.eq]
  have hcomm_sa : ∀ (x h : M), IsSelfAdjoint h → Commute (r * x * r) (r * h * r) :=
      fun x h hh ↦ by
    let y₁ : M := star ((1 + h) * r) * ((1 + h) * r)
    let y₂ : M := star ((1 - h) * r) * ((1 - h) * r)
    have hy₁_nn : 0 ≤ y₁ := star_mul_self_nonneg ((1 + h) * r)
    have hy₂_nn : 0 ≤ y₂ := star_mul_self_nonneg ((1 - h) * r)
    have hy₁_r : r * y₁ * r = y₁ := by
      dsimp [y₁]
      rw [star_mul, hr.isSelfAdjoint.star_eq, ← mul_assoc r (r * star (1 + h)),
        ← mul_assoc r r, hr.isIdempotentElem.eq]
      simp only [mul_assoc, hr.isIdempotentElem.eq]
    have hy₂_r : r * y₂ * r = y₂ := by
      dsimp [y₂]
      rw [star_mul, hr.isSelfAdjoint.star_eq, ← mul_assoc r (r * star (1 - h)),
        ← mul_assoc r r, hr.isIdempotentElem.eq]
      simp only [mul_assoc, hr.isIdempotentElem.eq]
    have hc₁ := commute_pos_corner_of_forall_proj hr (hcomm_proj x) hy₁_nn hy₁_r
    have hc₂ := commute_pos_corner_of_forall_proj hr (hcomm_proj x) hy₂_nn hy₂_r
    have hpol : r * h * r = (4⁻¹ : ℂ) • (y₁ - y₂) := by
      have hdiff : y₁ - y₂ = (4 : ℂ) • (r * h * r) := by
        dsimp [y₁, y₂]
        rw [star_mul, star_mul, star_add, star_sub, star_one, hh.star_eq,
          hr.isSelfAdjoint.star_eq]
        simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, mul_assoc]
        have h4 : (4 : ℂ) • (r * (h * r)) =
            r * (h * r) + r * (h * r) + r * (h * r) + r * (h * r) := by
          rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]
          simp only [add_smul, one_smul]
        rw [h4]
        abel
      rw [hdiff, smul_smul, inv_mul_cancel₀ (by norm_num : (4 : ℂ) ≠ 0), one_smul]
    rw [hpol]
    exact (hc₁.sub_right hc₂).smul_right (4⁻¹ : ℂ)
  rw [StarProjection.isAbelianProjection_iff]
  refine ⟨hr, fun x y ↦ ?_⟩
  let h₁ : M := y + star y
  let h₂ : M := Complex.I • (star y - y)
  have hh₁ : IsSelfAdjoint h₁ := by
    rw [IsSelfAdjoint, star_add, star_star, add_comm]
  have hh₂ : IsSelfAdjoint h₂ := by
    dsimp [h₂]
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_I, star_sub, star_star,
      neg_smul, ← smul_neg, neg_sub]
  have hlin : h₁ + Complex.I • h₂ = (2 : ℂ) • y := by
    dsimp [h₁, h₂]
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub,
      show (2 : ℂ) • y = y + y by rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]]
    abel
  have hy_decomp : r * y * r = (2⁻¹ : ℂ) • (r * h₁ * r + Complex.I • (r * h₂ * r)) := by
    have hmul : r * (h₁ + Complex.I • h₂) * r = (2 : ℂ) • (r * y * r) := by
      rw [hlin, mul_smul_comm, smul_mul_assoc]
    have hexp : r * (h₁ + Complex.I • h₂) * r = r * h₁ * r + Complex.I • (r * h₂ * r) := by
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [← hexp, hmul, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  rw [hy_decomp]
  exact ((hcomm_sa x h₁ hh₁).add_right
    ((hcomm_sa x h₂ hh₂).smul_right Complex.I)).smul_right (2⁻¹ : ℂ)

/-- In any nontrivial concrete von Neumann algebra $M$ with no central summands of type
$\mathrm{I}_1$, there exists a nontrivial $*$-projection $p \in M$ ($p \ne 0$, $p \ne 1$)
satisfying both two-sided annihilation conditions:
$(\forall a \in M,\, x a p = 0) \implies x = 0$ and
$(\forall a \in M,\, x a (1 - p) = 0) \implies x = 0$. -/
theorem exists_proj_fulfilling_annihilation_of_hasNoTypeIOneCentralSummand
    {M : VonNeumannAlgebra H} [Nontrivial M] (hM : M.HasNoTypeIOneCentralSummand) :
    ∃ p : M, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧
      (∀ x : M, (∀ a : M, x * a * p = 0) → x = 0) ∧
      (∀ x : M, (∀ a : M, x * a * (1 - p) = 0) → x = 0) := by
  let P : Set (Set M) := {S | (∀ v ∈ S, IsPartialIsometry v) ∧
    S.Pairwise (fun v w ↦
      (star v * v) * (star w * w) = 0 ∧ (v * star v) * (w * star w) = 0) ∧
    (∀ v ∈ S, ∀ w ∈ S, (star v * v) * (w * star w) = 0)}
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun v ⟨T, hTc, hvT⟩ ↦ (hc hTc).1 v hvT,
      fun v ⟨T₁, hT₁, hv⟩ w ⟨T₂, hT₂, hw⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2.1 (h hv) hw hne) (fun h ↦ (hc hT₁).2.1 hv (h hw) hne),
      fun v ⟨T₁, hT₁, hv⟩ w ⟨T₂, hT₂, hw⟩ ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2.2 v (h hv) w hw) (fun h ↦ (hc hT₁).2.2 v hv w (h hw))⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hpiS : ∀ v ∈ S, IsPartialIsometry v := hSP.1
  let W : M := sotSumPartialIsometry hpiS hSP.2.1
  obtain ⟨hW_pi, -, -, -, -, -, hW_src_eq, hW_rng_eq⟩ := sotSumPartialIsometry_spec hpiS hSP.2.1
  let p₁ : M := star W * W
  let p₂ : M := W * star W
  have hp₁ : IsStarProjection p₁ := hW_pi.isStarProjection_star_mul_self
  have hp₂ : IsStarProjection p₂ := hW_pi.isStarProjection_mul_star_self
  have hp₁_w : ∀ w : S, p₁ * (w.1 * star w.1) = 0 := fun w ↦ by
    dsimp [p₁]
    rw [hW_src_eq]
    exact projSupFamily_mul_eq_zero
      (fun v : S ↦ (hpiS v.1 v.2).isStarProjection_star_mul_self)
      (hpiS w.1 w.2).isStarProjection_mul_star_self (fun v ↦ hSP.2.2 v.1 v.2 w.1 w.2)
  have hp₂₁ : p₂ * p₁ = 0 := by
    dsimp [p₂]
    rw [hW_rng_eq]
    exact projSupFamily_mul_eq_zero
      (fun w : S ↦ (hpiS w.1 w.2).isStarProjection_mul_star_self) hp₁
      (fun w ↦ StarProjection.mul_eq_zero_symm_of_isStarProjection hp₁
        (hpiS w.1 w.2).isStarProjection_mul_star_self (hp₁_w w))
  have hp₁₂ : p₁ * p₂ = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hp₂ hp₁ hp₂₁
  let q₁₂ : M := p₁ + p₂
  have hq₁₂ : IsStarProjection q₁₂ := hp₁.add hp₂ hp₁₂
  let r : M := 1 - q₁₂
  have hr : IsStarProjection r := hq₁₂.one_sub
  have hp₁_r : p₁ * r = 0 := by
    dsimp [r, q₁₂]
    rw [mul_sub, mul_one, mul_add, hp₁.isIdempotentElem.eq, hp₁₂, add_zero, sub_self]
  have hp₂_r : p₂ * r = 0 := by
    dsimp [r, q₁₂]
    rw [mul_sub, mul_one, mul_add, hp₂₁, hp₂.isIdempotentElem.eq, zero_add, sub_self]
  have hr_p₂ : r * p₂ = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hp₂ hr hp₂_r
  have hv_le_p₁ : ∀ v : S, StarProjection.ProjLe (star v.1 * v.1) p₁ := fun v ↦ by
    dsimp [p₁]
    rw [hW_src_eq]
    exact projLe_projSupFamily _ (fun w : S ↦ (hpiS w.1 w.2).isStarProjection_star_mul_self) v
  have hv_le_p₂ : ∀ v : S, StarProjection.ProjLe (v.1 * star v.1) p₂ := fun v ↦ by
    dsimp [p₂]
    rw [hW_rng_eq]
    exact projLe_projSupFamily _ (fun w : S ↦ (hpiS w.1 w.2).isStarProjection_mul_star_self) v
  have hno_pi : ∀ u : M, IsPartialIsometry u → StarProjection.ProjLe (star u * u) r →
      StarProjection.ProjLe (u * star u) r → (star u * u) * (u * star u) = 0 → u = 0 :=
      fun u hu_pi hu_src hu_rng hu_orth ↦ by
    by_contra hu_ne
    have hsrc_orth : ∀ v : S, (star v.1 * v.1) * (star u * u) = 0 := fun v ↦
      mul_eq_zero_of_projLe_of_mul_eq_zero hu_pi.isStarProjection_star_mul_self hr
        (hv_le_p₁ v) hu_src hp₁_r
    have hrng_orth : ∀ v : S, (v.1 * star v.1) * (u * star u) = 0 := fun v ↦
      mul_eq_zero_of_projLe_of_mul_eq_zero hu_pi.isStarProjection_mul_star_self hr
        (hv_le_p₂ v) hu_rng hp₂_r
    have hcross_vu : ∀ v : S, (star v.1 * v.1) * (u * star u) = 0 := fun v ↦
      mul_eq_zero_of_projLe_of_mul_eq_zero hu_pi.isStarProjection_mul_star_self hr
        (hv_le_p₁ v) hu_rng hp₁_r
    have hcross_uv : ∀ v : S, (star u * u) * (v.1 * star v.1) = 0 := fun v ↦
      mul_eq_zero_of_projLe_of_mul_eq_zero (hpiS v.1 v.2).isStarProjection_mul_star_self hp₂
        hu_src (hv_le_p₂ v) hr_p₂
    have hu_not_mem : u ∉ S := fun huS ↦ by
      have h0 := hsrc_orth ⟨u, huS⟩
      rw [hu_pi.isStarProjection_star_mul_self.isIdempotentElem.eq] at h0
      exact hu_ne (star_mul_self_eq_zero.mp h0)
    have hinsP : insert u S ∈ P := by
      refine ⟨?_, ?_, ?_⟩
      · rintro v (rfl | hvS)
        · exact hu_pi
        · exact hpiS v hvS
      · rintro v (rfl | hv) w (rfl | hw) hne
        · exact absurd rfl hne
        · exact ⟨StarProjection.mul_eq_zero_symm_of_isStarProjection
              (hpiS w hw).isStarProjection_star_mul_self
              hu_pi.isStarProjection_star_mul_self (hsrc_orth ⟨w, hw⟩),
            StarProjection.mul_eq_zero_symm_of_isStarProjection
              (hpiS w hw).isStarProjection_mul_star_self
              hu_pi.isStarProjection_mul_star_self (hrng_orth ⟨w, hw⟩)⟩
        · exact ⟨hsrc_orth ⟨v, hv⟩, hrng_orth ⟨v, hv⟩⟩
        · exact hSP.2.1 hv hw hne
      · rintro v (rfl | hv) w (rfl | hw)
        · exact hu_orth
        · exact hcross_uv ⟨w, hw⟩
        · exact hcross_vu ⟨v, hv⟩
        · exact hSP.2.2 v hv w hw
    exact hu_not_mem (hSmax hinsP (Set.subset_insert u S) (Set.mem_insert u S))
  have hr_ab : StarProjection.IsAbelianProjection r :=
    isAbelianProjection_of_no_orthog_partialIsometry hr hno_pi
  have hp₁₂_equiv : StarProjection.MurrayVonNeumannEquiv p₁ p₂ :=
    StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨W, rfl, rfl⟩
  have hcs_eq : centralSupport M p₁ = centralSupport M p₂ :=
    centralSupport_eq_of_murrayVonNeumannEquiv M hp₁ hp₂ hp₁₂_equiv
  let c : M := 1 - centralSupport M p₁
  have hc : StarProjection.IsCentralStarProjection c :=
    isCentralStarProjection_one_sub_local (isCentralStarProjection_centralSupport M p₁)
  have hcp₁ : c * p₁ = 0 := by
    dsimp [c]; rw [sub_mul, one_mul, mul_centralSupport_eq_self M p₁, sub_self]
  have hcp₂ : c * p₂ = 0 := by
    dsimp [c]; rw [hcs_eq, sub_mul, one_mul, mul_centralSupport_eq_self M p₂, sub_self]
  have hcr_eq : c = c * r := by
    dsimp [r, q₁₂]
    rw [mul_sub, mul_one, mul_add, hcp₁, hcp₂, add_zero, sub_zero]
  have hc_le_r : StarProjection.ProjLe c r := by
    rw [StarProjection.projLe_iff, hcr_eq, mul_assoc, hr.isIdempotentElem.eq]
  have hc_ab : StarProjection.IsAbelianProjection c :=
    isAbelianProjection_of_projLe hr_ab hc.isStarProjection hc_le_r
  have hc0 : c = 0 := by
    by_contra hc_ne
    exact hM c hc hc_ne hc_ab
  have hcs_p₁ : centralSupport M p₁ = 1 := (sub_eq_zero.mp hc0).symm
  have hcs_p₂ : centralSupport M p₂ = 1 := hcs_eq ▸ hcs_p₁
  have hp₂_le : StarProjection.ProjLe p₂ (1 - p₁) := by
    rw [StarProjection.projLe_iff, mul_sub, mul_one, hp₂₁, sub_zero]
  have hcs_1_sub : centralSupport M (1 - p₁) = 1 := by
    have hle := centralSupport_mono_projLe M hp₂ hp₁.one_sub hp₂_le
    rw [hcs_p₂, StarProjection.projLe_iff, one_mul] at hle
    exact hle
  refine ⟨p₁, hp₁, ?_, ?_, ?_, ?_⟩
  · intro hp0
    have h0 : centralSupport M p₁ = 0 := (centralSupport_eq_zero_iff M p₁).mpr hp0
    rw [hcs_p₁] at h0
    exact one_ne_zero h0
  · intro hp1
    have h0 : centralSupport M (1 - p₁) = 0 :=
      (centralSupport_eq_zero_iff M (1 - p₁)).mpr (by rw [hp1, sub_self])
    rw [hcs_1_sub] at h0
    exact one_ne_zero h0
  · intro x hx
    have h := mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero_general hx
    rwa [hcs_p₁, mul_one] at h
  · intro x hx
    have h := mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero_general hx
    rwa [hcs_1_sub, mul_one] at h

/-! ### Factors: Primality and Existence of Nontrivial Projections -/

private lemma eq_zero_or_eq_one_of_isCentralStarProjection_of_isFactor
    {M : VonNeumannAlgebra H} (hM : M.IsFactor) {z : M}
    (hz : StarProjection.IsCentralStarProjection z) : z = 0 ∨ z = 1 := by
  by_cases hnt : Nontrivial M
  · have hz_mem_center : z.1 ∈ M.center := by
      rw [mem_center_iff]
      refine ⟨z.2, mem_commutant_iff.mpr fun a ha ↦ ?_⟩
      simpa only [MulMemClass.coe_mul] using congrArg Subtype.val (hz.mul_comm ⟨a, ha⟩)
    have hz_bot : z.1 ∈ (⊥ : VonNeumannAlgebra H) := by
      rwa [isFactor_iff.mp hM] at hz_mem_center
    obtain ⟨c, hc⟩ := mem_bot.mp hz_bot
    have hzc : z = c • (1 : M) := by
      apply Subtype.ext
      rw [← hc, Algebra.algebraMap_eq_smul_one]
      rfl
    by_cases hc0 : c = 0
    · left; rw [hzc, hc0, zero_smul]
    · right
      have hidem : (c * c) • (1 : M) = c • (1 : M) := by
        calc (c * c) • (1 : M) = (c • (1 : M)) * (c • (1 : M)) := by
              rw [mul_smul_comm, smul_mul_assoc, mul_one, smul_smul]
          _ = z * z := by rw [← hzc]
          _ = z := hz.isStarProjection.isIdempotentElem.eq
          _ = c • (1 : M) := hzc
      have hsub : (c * (c - 1)) • (1 : M) = 0 := by
        rw [mul_sub, mul_one, sub_smul, hidem, sub_self]
      have hprod0 : c * (c - 1) = 0 := by
        by_contra hne
        exact one_ne_zero (by
          rw [← one_smul ℂ (1 : M), ← inv_mul_cancel₀ hne, mul_smul, hsub, smul_zero])
      have hc1 : c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hc0)
      rw [hzc, hc1, one_smul]
  · left
    exact (not_nontrivial_iff_subsingleton.mp hnt).elim z 0

/-- Every nontrivial factor von Neumann algebra $M$ is a prime ring (`IsPrimeRing M`). -/
theorem isPrimeRing_of_isFactor {M : VonNeumannAlgebra H} [Nontrivial M] (hM : M.IsFactor) :
    IsPrimeRing M := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨inferInstance, fun x y hzero ↦ ?_⟩
  rw [or_iff_not_imp_right]
  intro hy
  have hz_ne : centralSupport M y ≠ 0 := mt (centralSupport_eq_zero_iff M y).mp hy
  have hz_one : centralSupport M y = 1 :=
    (eq_zero_or_eq_one_of_isCentralStarProjection_of_isFactor hM
      (isCentralStarProjection_centralSupport M y)).resolve_left hz_ne
  have hx0 := mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero_general hzero
  rwa [hz_one, mul_one] at hx0

private lemma nontrivial_of_two_le_rank {M : VonNeumannAlgebra H}
    (hrank : 2 ≤ Module.rank ℂ M) : Nontrivial M := by
  by_contra hnt
  have : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnt
  rw [rank_subsingleton'] at hrank
  exact not_le_of_gt (by norm_num : (0 : Cardinal) < 2) hrank

/-- Every factor von Neumann algebra $M$ with $2 \le \mathrm{rank}_{\mathbb{C}} M$ has no central
summands of type $\mathrm{I}_1$. -/
theorem hasNoTypeIOneCentralSummand_of_isFactor {M : VonNeumannAlgebra H}
    (hM : M.IsFactor) (hrank : 2 ≤ Module.rank ℂ M) :
    M.HasNoTypeIOneCentralSummand := by
  rw [hasNoTypeIOneCentralSummand_iff]
  intro z hz hz0 hab
  have hz1 : z = 1 :=
    (eq_zero_or_eq_one_of_isCentralStarProjection_of_isFactor hM hz).resolve_left hz0
  rw [hz1] at hab
  have hcomm_all : ∀ x y : M, x * y = y * x := fun x y ↦ by
    simpa only [one_mul, mul_one] using hab.corner_mul_comm x y
  have hspan : Submodule.span ℂ ({(1 : M)} : Set M) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_center : x.1 ∈ M.center := by
      rw [mem_center_iff]
      refine ⟨x.2, mem_commutant_iff.mpr fun y hy ↦ ?_⟩
      simpa only [MulMemClass.coe_mul] using (congrArg Subtype.val (hcomm_all x ⟨y, hy⟩)).symm
    rw [isFactor_iff.mp hM, mem_bot] at hx_center
    obtain ⟨c, hc⟩ := hx_center
    have hxc : x = c • (1 : M) := by
      apply Subtype.ext
      rw [SetLike.val_smul, OneMemClass.coe_one, ← Algebra.algebraMap_eq_smul_one, hc]
    rw [hxc]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton (1 : M)))
  have hle : Module.rank ℂ M ≤ 1 := by
    calc Module.rank ℂ M
        = Module.rank ℂ (⊤ : Submodule ℂ M) := (_root_.rank_top ℂ M).symm
      _ = Module.rank ℂ (Submodule.span ℂ ({(1 : M)} : Set M)) := by rw [hspan]
      _ ≤ Cardinal.mk ({(1 : M)} : Set M) := rank_span_le _
      _ = 1 := Cardinal.mk_singleton (1 : M)
  exact not_le_of_gt (lt_of_le_of_lt hle (by norm_num : (1 : Cardinal) < 2)) hrank

/-- Every factor von Neumann algebra $M$ with $2 \le \mathrm{rank}_{\mathbb{C}} M$ contains a
nontrivial $*$-projection $p \in M$ ($p \ne 0$ and $p \ne 1$). -/
theorem exists_nontrivial_starProjection_of_isFactor {M : VonNeumannAlgebra H}
    (hM : M.IsFactor) (hrank : 2 ≤ Module.rank ℂ M) :
    ∃ p : M, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 := by
  have : Nontrivial M := nontrivial_of_two_le_rank hrank
  obtain ⟨p, hp, hp0, hp1, -, -⟩ :=
    exists_proj_fulfilling_annihilation_of_hasNoTypeIOneCentralSummand
      (hasNoTypeIOneCentralSummand_of_isFactor hM hrank)
  exact ⟨p, hp, hp0, hp1⟩

end Structure

/-! ### Concrete Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section ConcreteTwoDim

/-- On `EuclideanSpace ℂ (Fin 2)`, the full operator algebra $\mathcal{B}(\mathbb{C}^2) = \top$ has
no central summands of type $\mathrm{I}_1$. -/
theorem hasNoTypeIOneCentralSummand_top_fin_two :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).HasNoTypeIOneCentralSummand := by
  rw [hasNoTypeIOneCentralSummand_iff_forall_central_not_commute]
  intro z hz hz0
  have hz1 : z = 1 :=
    (eq_zero_or_eq_one_of_isCentralStarProjection_of_isFactor isFactor_top hz).resolve_left hz0
  let e₀ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 1 1
  let x : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
    ⟨diagTwoStarAlgHom ![1, 0], mem_top⟩
  let y : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
    ⟨(innerSL ℂ e₀).smulRight e₁, mem_top⟩
  refine ⟨x, y, ?_⟩
  rw [hz1, one_mul, one_mul]
  intro hcomm
  have heval := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1)
    (DFunLike.congr_fun (congrArg Subtype.val hcomm) e₀)
  have hx_e₀ : diagTwoStarAlgHom ![1, 0] e₀ = e₀ := by
    ext k; fin_cases k <;> simp [e₀]
  have hy_e₀ : ((innerSL ℂ e₀).smulRight e₁) e₀ = e₁ := by
    simp [e₀, e₁]
  simp only [MulMemClass.coe_mul, mul_apply_eq_comp, x, y, hx_e₀, hy_e₀,
    diagTwoStarAlgHom_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul] at heval
  have he₁ : e₁ 1 = 1 := by simp [e₁]
  rw [he₁] at heval
  exact zero_ne_one heval

/-- On `EuclideanSpace ℂ (Fin 2)`, the abelian diagonal von Neumann algebra
`diagVonNeumannAlgebra` ($\mathbb{C} \oplus \mathbb{C}$) fails `HasNoTypeIOneCentralSummand`. -/
theorem not_hasNoTypeIOneCentralSummand_diag :
    ¬ diagVonNeumannAlgebra.HasNoTypeIOneCentralSummand := by
  rw [hasNoTypeIOneCentralSummand_iff]
  push Not
  refine ⟨1, StarProjection.isCentralStarProjection_one, ?_, ?_⟩
  · intro h10
    have heval := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
      (DFunLike.congr_fun (congrArg Subtype.val h10) (PiLp.single 2 0 (1 : ℂ)))
    simp at heval
  · rw [StarProjection.isAbelianProjection_iff]
    refine ⟨.one _, fun x y ↦ ?_⟩
    simp only [one_mul, mul_one]
    exact Subtype.ext (mul_comm_of_mem_diagVonNeumannAlgebra x.2 y.2)

end ConcreteTwoDim

end VonNeumannAlgebra
