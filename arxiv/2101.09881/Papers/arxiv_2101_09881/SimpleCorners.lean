module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881v1,
   https://arxiv.org/abs/2101.09881v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import Papers.arxiv_2101_09881.Defs

import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Simplicity, Corner Compression, and Glimm Halving in Simple Unital $C^*$-Algebras

Simplicity of matrix amplifications $\mathrm{M}_m(A)$ ($m \ge 1$) and nonzero projection corners
$p A p$ of simple unital $C^*$-algebras, invariance of Cuntz subequivalence inside $p A p$,
nonzero positive corner compression below arbitrary nonzero positive elements, and Glimm $m$-halving
for infinite-dimensional simple unital $C^*$-algebras (used in Lemma 2.4 of `arXiv:2101.09881v1`),
formalized in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».isSimpleCStarAlgebra_cstarMatrix_of_isSimple`,
  `Papers.«arxiv-2101.09881».isSimpleCStarAlgebra_corner`,
  `Papers.«arxiv-2101.09881».exists_mul_mul_ne_zero_of_isSimple`: simplicity of $\mathrm{M}_m(A)$
  ($m \ge 1$) and nonzero corners $p A p$, and primeness witness $b x c \ne 0$.
- `Papers.«arxiv-2101.09881».cuntzSubequiv_corner_iff`,
  `Papers.«arxiv-2101.09881».exists_corner_pos_cuntzSubequiv`,
  `Papers.«arxiv-2101.09881».exists_pos_nsmul_le_of_not_finiteDimensional`: exact agreement of Cuntz
  subequivalence in $p A p$ and $A$, nonzero positive corner compression below any nonzero positive
  element, and infinite-dimensional Glimm $m$-halving $m \langle a_0 \rangle \le \langle d \rangle$.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`.
- Section 2, Lemma 2.4 (`\label{lem:2.6}`, lines 172--176): structural simplicity and Glimm halving
  ingredients for $\mathrm{ATA}\mathcal{P}$ permanence.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule Matrix WithCStarModule

namespace Papers.arxiv_2101_09881

section SimplicityAndHalving

private def singleEntryHom {A : Type*} [CStarAlgebra A]
    {m : ℕ} (i : Fin m) : A →⋆ₙₐ[ℂ] CStarMatrix (Fin m) (Fin m) A where
  toFun a := CStarMatrix.ofMatrix (Matrix.single i i a)
  map_smul' c a := by ext r s; by_cases hir : i = r <;> by_cases his : i = s <;>
    simp [Matrix.single_apply, hir, his]
  map_zero' := by ext r s; simp
  map_add' _ _ := by ext r s; simp [Matrix.single_apply, ite_add_zero]
  map_mul' a b := by
    ext r s; simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    by_cases hir : i = r <;> by_cases his : i = s <;> simp [hir, his]
  map_star' a := by
    ext r s; by_cases hir : i = r <;> by_cases his : i = s <;>
      simp [CStarMatrix.star_apply, Matrix.single_apply, hir, his, apply_ite star]

private lemma single_mul_cstarMatrix_mul_single {A : Type*} [CStarAlgebra A]
    {m : ℕ} (r i j s : Fin m)
    (M : CStarMatrix (Fin m) (Fin m) A) :
    (CStarMatrix.ofMatrix (Matrix.single r i (1 : A)) : CStarMatrix (Fin m) (Fin m) A) * M *
      CStarMatrix.ofMatrix (Matrix.single j s (1 : A)) =
      CStarMatrix.ofMatrix (Matrix.single r s (M i j)) := by
  ext p q
  have hL (k : Fin m) :
      ((CStarMatrix.ofMatrix (Matrix.single r i (1 : A)) : CStarMatrix (Fin m) (Fin m) A) * M)
        p k = if r = p then M i k else 0 := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl.symm]) (by simp)]
    by_cases hrp : r = p <;> simp [hrp]
  rw [CStarMatrix.mul_apply]; simp_rw [hL]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
  by_cases hrp : r = p <;> by_cases hsq : s = q <;> simp [hrp, hsq]

private lemma ideal_eq_top_of_one_mem {B : Type*} [CStarAlgebra B] {I : TwoSidedIdeal B}
    (h1 : (1 : B) ∈ I) : I = ⊤ :=
  TwoSidedIdeal.ext fun w ↦ ⟨fun _ ↦ trivial, fun _ ↦ by simpa using I.mul_mem_left w 1 h1⟩

private def closedMulSpanSubmodule {A : Type*} [CStarAlgebra A] (S : Set A) : Submodule ℂ A :=
  Submodule.span ℂ {z : A | ∃ x : A, ∃ b ∈ S, ∃ y : A, x * b * y = z}

private def closedMulSpanIdeal {A : Type*} [CStarAlgebra A] (S : Set A) : TwoSidedIdeal A :=
  let M := closedMulSpanSubmodule S
  have hmul_l : ∀ (a : A) {u : A}, u ∈ M → a * u ∈ M := fun a {u} hu ↦
    Submodule.span_induction
      (fun _ ⟨x, b, hb, y, hy⟩ ↦
        Submodule.subset_span ⟨a * x, b, hb, y, by rw [← hy]; noncomm_ring⟩)
      (by simp) (fun u v _ _ hu hv ↦ by rw [mul_add]; exact M.add_mem hu hv)
      (fun c u _ hu ↦ by rw [mul_smul_comm]; exact M.smul_mem c hu) hu
  have hmul_r : ∀ (a : A) {u : A}, u ∈ M → u * a ∈ M := fun a {u} hu ↦
    Submodule.span_induction
      (fun _ ⟨x, b, hb, y, hy⟩ ↦
        Submodule.subset_span ⟨x, b, hb, y * a, by rw [← hy]; noncomm_ring⟩)
      (by simp) (fun u v _ _ hu hv ↦ by rw [add_mul]; exact M.add_mem hu hv)
      (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact M.smul_mem c hu) hu
  TwoSidedIdeal.mk' (closure (M : Set A)) (subset_closure M.zero_mem)
    (fun {u v} hu hv ↦ map_mem_closure₂ continuous_add hu hv fun _ hx _ hy ↦ M.add_mem hx hy)
    (fun {u} hu ↦ map_mem_closure continuous_neg hu fun _ hx ↦ M.neg_mem hx)
    (fun {a u} hu ↦ map_mem_closure (f := fun x ↦ a * x) (continuous_const_mul a) hu
      fun _ hx ↦ hmul_l a hx)
    (fun {u a} hu ↦ map_mem_closure (f := fun x ↦ x * a) (continuous_mul_const a) hu
      fun _ hx ↦ hmul_r a hx)

private lemma coe_closedMulSpanIdeal {A : Type*} [CStarAlgebra A] (S : Set A) :
    (closedMulSpanIdeal S : Set A) = closure (closedMulSpanSubmodule S : Set A) := by
  dsimp [closedMulSpanIdeal]; rw [TwoSidedIdeal.coe_mk']

private lemma isClosed_closedMulSpanIdeal {A : Type*} [CStarAlgebra A] (S : Set A) :
    IsClosed (closedMulSpanIdeal S : Set A) := by
  rw [coe_closedMulSpanIdeal]; exact isClosed_closure

private lemma mem_closedMulSpanIdeal {A : Type*} [CStarAlgebra A] {S : Set A} {b : A}
    (hb : b ∈ S) : b ∈ closedMulSpanIdeal S := by
  change b ∈ (closedMulSpanIdeal S : Set A); rw [coe_closedMulSpanIdeal]
  exact subset_closure (Submodule.subset_span ⟨1, b, hb, 1, by simp⟩)

/-- If $A$ is a simple unital $C^*$-algebra and $m \ge 1$, then $\mathrm{M}_m(A)$ is simple. -/
theorem isSimpleCStarAlgebra_cstarMatrix_of_isSimple {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {m : ℕ} (hm : 1 ≤ m)
    (hS : CStarAlgebra.IsSimpleCStarAlgebra A) :
    CStarAlgebra.IsSimpleCStarAlgebra (CStarMatrix (Fin m) (Fin m) A) := by
  rw [CStarAlgebra.isSimpleCStarAlgebra_iff] at hS ⊢
  have _ : Nontrivial A := hS.1
  let z0 : Fin m := ⟨0, hm⟩
  refine ⟨⟨0, 1, fun h01 ↦ zero_ne_one
    (congrArg (fun M : CStarMatrix (Fin m) (Fin m) A ↦ M z0 z0) h01)⟩, fun J hJ ↦ ?_⟩
  let φ := singleEntryHom (A := A) z0
  let I : TwoSidedIdeal A := J.comap φ
  have hI_set : (I : Set A) = φ ⁻¹' (J : Set (CStarMatrix (Fin m) (Fin m) A)) :=
    Set.ext fun _ ↦ TwoSidedIdeal.mem_comap φ
  rcases hS.2 I (hI_set ▸ hJ.preimage (map_continuous φ)) with hbot | htop
  · left; refine TwoSidedIdeal.ext fun M ↦ ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
    · rw [TwoSidedIdeal.mem_bot]; refine CStarMatrix.ext fun i j ↦ ?_
      have hmemJ : φ (M i j) ∈ J := by
        change CStarMatrix.ofMatrix (Matrix.single z0 z0 (M i j)) ∈ J
        rw [← single_mul_cstarMatrix_mul_single z0 i j z0 M]
        exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hM)
      have hmemI : M i j ∈ I := (TwoSidedIdeal.mem_comap φ).mpr hmemJ
      rwa [hbot, TwoSidedIdeal.mem_bot] at hmemI
    · rw [TwoSidedIdeal.mem_bot] at hM; exact hM.symm ▸ J.zero_mem
  · right
    have hz0J : CStarMatrix.ofMatrix (Matrix.single z0 z0 (1 : A)) ∈ J :=
      (TwoSidedIdeal.mem_comap φ).mp (show (1 : A) ∈ I by rw [htop]; trivial)
    have hdiagJ (i : Fin m) : CStarMatrix.ofMatrix (Matrix.single i i (1 : A)) ∈ J := by
      have heq := single_mul_cstarMatrix_mul_single i z0 z0 i
        (CStarMatrix.ofMatrix (Matrix.single z0 z0 (1 : A)))
      simp only [CStarMatrix.ofMatrix_apply, Matrix.single_apply_same] at heq
      exact heq ▸ J.mul_mem_right _ _ (J.mul_mem_left _ _ hz0J)
    have hone : (1 : CStarMatrix (Fin m) (Fin m) A) =
        ∑ i : Fin m, CStarMatrix.ofMatrix (Matrix.single i i (1 : A)) := by
      ext r s
      simp only [CStarMatrix.one_apply, CStarMatrix.sum_apply, CStarMatrix.ofMatrix_apply,
        Matrix.single_apply]
      rw [Finset.sum_eq_single r (fun k _ hk ↦ by simp [hk]) (by simp)]
      by_cases hrs : r = s <;> simp [hrs]
    exact ideal_eq_top_of_one_mem
      (hone ▸ sum_mem fun i _ ↦ hdiagJ i)

/-- Every nonzero projection corner $p A p$ of a simple unital $C^*$-algebra $A$ is simple. -/
theorem isSimpleCStarAlgebra_corner {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (hp0 : p ≠ 0) (hS : CStarAlgebra.IsSimpleCStarAlgebra A) :
    CStarAlgebra.IsSimpleCStarAlgebra hp.corner := by
  rw [CStarAlgebra.isSimpleCStarAlgebra_iff] at hS ⊢
  refine ⟨⟨0, 1, fun h01 ↦ hp0 (congrArg Subtype.val h01).symm⟩, fun J hJ ↦ ?_⟩
  let S : Set A := Subtype.val '' (J : Set hp.corner)
  have hS_closed : IsClosed S :=
    (IsClosed.isClosedEmbedding_subtypeVal hp.isClosed_corner).isClosedMap _ hJ
  let I : TwoSidedIdeal A := closedMulSpanIdeal S
  have hcomp_S : ∀ w ∈ I, p * w * p ∈ S := by
    have hsmul_J : ∀ (c : ℂ) {z : hp.corner}, z ∈ J → c • z ∈ J := fun c {z} hz ↦ by
      rw [← smul_one_mul c z]
      exact J.mul_mem_left (c • (1 : hp.corner)) z hz
    have hM : ∀ w ∈ closedMulSpanSubmodule S, p * w * p ∈ S := fun w hw ↦
      Submodule.span_induction
        (fun _ ⟨x, b, ⟨z, hzJ, hzb⟩, y, hxy⟩ ↦ by
          let x' : hp.corner := ⟨p * x * p, hp.mul_mem_corner x⟩
          let y' : hp.corner := ⟨p * y * p, hp.mul_mem_corner y⟩
          refine ⟨x' * z * y', J.mul_mem_right _ _ (J.mul_mem_left _ _ hzJ), ?_⟩
          change (p * x * p) * (z : A) * (p * y * p) = p * _ * p
          rw [← hxy, ← hzb]
          have h1 : p * (z : A) * p = (z : A) := z.2
          calc (p * x * p) * (z : A) * (p * y * p)
              = p * x * (p * (z : A) * p) * y * p := by noncomm_ring
            _ = p * (x * (z : A) * y) * p := by rw [h1]; noncomm_ring)
        ⟨0, J.zero_mem, by simp⟩
        (fun u v _ _ ⟨zu, hzu, hu⟩ ⟨zv, hzv, hv⟩ ↦
          ⟨zu + zv, J.add_mem hzu hzv, by
            change (zu : A) + (zv : A) = _; rw [hu, hv]; noncomm_ring⟩)
        (fun c u _ ⟨zu, hzu, hu⟩ ↦
          ⟨c • zu, hsmul_J c hzu, by
            change c • (zu : A) = p * (c • u) * p; rw [hu, mul_smul_comm, smul_mul_assoc]⟩) hw
    intro w hw
    have hw_cl : w ∈ closure (closedMulSpanSubmodule S : Set A) := by
      change w ∈ (I : Set A) at hw; rwa [coe_closedMulSpanIdeal] at hw
    exact closure_minimal (fun _ hx ↦ hM _ hx)
      (hS_closed.preimage ((continuous_const_mul p).mul_const p)) hw_cl
  rcases hS.2 I (isClosed_closedMulSpanIdeal S) with hbot | htop
  · left; refine TwoSidedIdeal.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · rw [TwoSidedIdeal.mem_bot]
      have hzI : (z : A) ∈ I := mem_closedMulSpanIdeal ⟨z, hz, rfl⟩
      rw [hbot, TwoSidedIdeal.mem_bot] at hzI; exact Subtype.ext hzI
    · rw [TwoSidedIdeal.mem_bot] at hz; exact hz.symm ▸ J.zero_mem
  · right
    obtain ⟨z, hzJ, hzp⟩ := hcomp_S 1 (by rw [htop]; trivial)
    rw [mul_one, hp.isIdempotentElem.eq] at hzp
    exact ideal_eq_top_of_one_mem (Subtype.ext (hzp.trans (hp.coe_one_corner).symm) ▸ hzJ)

/-- Any simple unital $C^*$-algebra is prime: $b \ne 0$ and $c \ne 0$ imply
$\exists x \in A,\, b x c \ne 0$. -/
theorem exists_mul_mul_ne_zero_of_isSimple {A : Type*} [CStarAlgebra A]
    (hS : CStarAlgebra.IsSimpleCStarAlgebra A) {b c : A} (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ x : A, b * x * c ≠ 0 := by
  by_contra hall; push Not at hall
  let K : TwoSidedIdeal A := TwoSidedIdeal.mk' {w : A | ∀ x : A, b * x * w = 0}
    (fun x ↦ mul_zero (b * x))
    (fun {u v} hu hv x ↦ by rw [mul_add, hu x, hv x, add_zero])
    (fun {u} hu x ↦ by rw [mul_neg, hu x, neg_zero])
    (fun {a u} hu x ↦ by rw [← mul_assoc, mul_assoc b x a]; exact hu (x * a))
    (fun {u a} hu x ↦ by rw [← mul_assoc, hu x, zero_mul])
  have hK_coe : (K : Set A) = ⋂ x : A, {w : A | b * x * w = 0} := by
    rw [TwoSidedIdeal.coe_mk']; ext w; simp
  have hK_closed : IsClosed (K : Set A) := hK_coe ▸ isClosed_iInter fun x ↦
    isClosed_eq (continuous_const_mul (b * x)) continuous_const
  have hcK : c ∈ K := by change c ∈ (K : Set A); rw [TwoSidedIdeal.coe_mk']; exact hall
  rcases (CStarAlgebra.isSimpleCStarAlgebra_iff A).mp hS |>.2 K hK_closed with hbot | htop
  · rw [hbot, TwoSidedIdeal.mem_bot] at hcK; exact hc hcK
  · have h1K : (1 : A) ∈ (K : Set A) := by rw [htop]; trivial
    rw [TwoSidedIdeal.coe_mk'] at h1K; exact hb (by simpa using h1K 1)

/-- Cuntz subequivalence inside a projection corner $p A p$ coincides with Cuntz subequivalence of
the underlying elements in $A$. -/
theorem cuntzSubequiv_corner_iff {A : Type*} [NonUnitalCStarAlgebra A]
    {p : A} (hp : IsStarProjection p) {x y : hp.corner} :
    CStarAlgebra.CuntzSubequiv x y ↔ CStarAlgebra.CuntzSubequiv (x : A) (y : A) := by
  refine ⟨fun h ↦ h.map (NonUnitalStarSubalgebraClass.subtype hp.corner), fun h ε hε ↦ ?_⟩
  obtain ⟨d, hd⟩ := h ε hε
  let d' : hp.corner := ⟨p * d * p, hp.mul_mem_corner d⟩
  refine ⟨d', ?_⟩
  have hcomp : ((star d' * y * d' - x : hp.corner) : A) =
      p * (star d * (y : A) * d - (x : A)) * p := by
    have hs : ((star d' : hp.corner) : A) = p * star d * p := by
      change star (p * d * p) = _; rw [star_mul, star_mul, hp.isSelfAdjoint.star_eq]; noncomm_ring
    change ((star d' : hp.corner) : A) * (y : A) * (p * d * p) - (x : A) = _
    rw [hs]
    have hx2 : p * (x : A) * p = (x : A) := x.2
    have hy2 : p * (y : A) * p = (y : A) := y.2
    calc (p * star d * p) * (y : A) * (p * d * p) - (x : A)
        = p * star d * (p * (y : A) * p) * d * p - p * (x : A) * p := by
            rw [hx2]; noncomm_ring
      _ = p * (star d * (y : A) * d - (x : A)) * p := by rw [hy2]; noncomm_ring
  have hp1 : ‖p‖ ≤ 1 := hp.norm_le
  calc ‖star d' * y * d' - x‖
      = ‖p * (star d * (y : A) * d - (x : A)) * p‖ := congrArg norm hcomp
    _ ≤ ‖p‖ * ‖star d * (y : A) * d - (x : A)‖ * ‖p‖ := norm_mul₃_le
    _ ≤ 1 * ‖star d * (y : A) * d - (x : A)‖ * 1 := by gcongr
    _ < ε := by linarith

/-- In a simple unital $C^*$-algebra $A$, for any nonzero $*$-projection $p \in A$ and any nonzero
positive element $d \in A_+$, there exists a nonzero positive element $a_E \in (p A p)_+$ Cuntz
subequivalent to $d$ in $A$. -/
theorem exists_corner_pos_cuntzSubequiv {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hS : CStarAlgebra.IsSimpleCStarAlgebra A) {p : A}
    (hp : IsStarProjection p) (hp0 : p ≠ 0) {d : A} (hd : 0 ≤ d) (hd0 : d ≠ 0) :
    ∃ a_E : hp.corner, 0 ≤ a_E ∧ a_E ≠ 0 ∧ CStarAlgebra.CuntzSubequiv (a_E : A) d := by
  obtain ⟨x, hx0⟩ := exists_mul_mul_ne_zero_of_isSimple hS hp0 hd0
  let sd : A := CFC.sqrt d
  have hsd_sa : star sd = sd := (CFC.sqrt_nonneg d).isSelfAdjoint.star_eq
  have hsd_sq : sd * sd = d := CFC.sqrt_mul_sqrt_self d hd
  let v : A := p * x * sd
  have hv0 : v ≠ 0 := fun hv ↦ hx0 (by
    rw [← hsd_sq, ← mul_assoc (p * x), show p * x * sd = v from rfl, hv, zero_mul])
  have hvstar0 : v * star v ≠ 0 := fun h0 ↦ hv0 <| norm_eq_zero.mp <| by
    have hn := CStarRing.norm_self_mul_star (x := v)
    rw [h0, norm_zero] at hn; nlinarith [norm_nonneg v]
  have hveq : v * star v = p * (x * d * star x) * p := by
    simp only [v, star_mul, hsd_sa, hp.isSelfAdjoint.star_eq]
    rw [show p * x * sd * (sd * (star x * p)) = p * (x * (sd * sd) * star x) * p by noncomm_ring,
      hsd_sq]
  let a_E : hp.corner := ⟨p * (x * d * star x) * p, hp.mul_mem_corner _⟩
  have ha_nonneg : 0 ≤ (a_E : A) := by
    change 0 ≤ p * (x * d * star x) * p; rw [← hveq]
    simpa only [star_star] using star_mul_self_nonneg (star v)
  have hcomp : (a_E : A) = star (star x * p) * d * (star x * p) := by
    change p * (x * d * star x) * p = _
    rw [star_mul, star_star, hp.isSelfAdjoint.star_eq]; noncomm_ring
  exact ⟨a_E, ha_nonneg, fun h0 ↦ hvstar0 (hveq.trans (congrArg Subtype.val h0)),
    hcomp ▸ CStarAlgebra.cuntzSubequiv_star_mul_mul d (star x * p)⟩

private lemma cuntzSubequiv_mul_self_star_sandwich {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x : A} (hx : 0 ≤ x) (w : A) :
    CStarAlgebra.CuntzSubequiv (x * (w * star w) * x) x := by
  have hx_sa : IsSelfAdjoint x := hx.isSelfAdjoint
  have hx2 : 0 ≤ x * x := by simpa only [hx_sa.star_eq] using star_mul_self_nonneg x
  have hww_nn : 0 ≤ w * star w := by simpa only [star_star] using star_mul_self_nonneg (star w)
  let M : ℝ := ‖w * star w‖ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hww_le : w * star w ≤ M • (1 : A) :=
    ((IsSelfAdjoint.of_nonneg hww_nn).le_algebraMap_norm_self.trans_eq
      (Algebra.algebraMap_eq_smul_one _)).trans
      (smul_le_smul_of_nonneg_right (by dsimp [M]; linarith) zero_le_one)
  have hconj_le : x * (w * star w) * x ≤ M • (x * x) := by
    simpa only [mul_smul_comm, smul_mul_assoc, mul_one] using hx_sa.conjugate_le_conjugate hww_le
  let c : ℂ := (Real.sqrt M : ℂ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM_pos).ne'
  have hc_sq : ‖c‖ ^ 2 = M := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg M), Real.sq_sqrt hM_pos.le]
  exact (CStarAlgebra.CuntzSubequiv.of_le (hx_sa.conjugate_nonneg hww_nn) (hc_sq ▸ hconj_le)).trans
    (((CStarAlgebra.cuntzEquiv_norm_sq_smul hx2 hc0).subequiv_right).trans
      (CStarAlgebra.cuntzEquiv_mul_self hx).subequiv_right)

private lemma ofLevelOne_add_le_of_mul_eq_zero {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x₁ x₂ : A} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (h12 : x₁ * x₂ = 0) :
    CuntzSemigroup.ofLevelOne x₁ hx₁ + CuntzSemigroup.ofLevelOne x₂ hx₂ ≤
      CuntzSemigroup.ofLevelOne (x₁ + x₂) (add_nonneg hx₁ hx₂) := by
  have hx₁_sa : star x₁ = x₁ := hx₁.isSelfAdjoint.star_eq
  have hx₂_sa : star x₂ = x₂ := hx₂.isSelfAdjoint.star_eq
  have h21 : x₂ * x₁ = 0 := by
    simpa only [star_mul, star_zero, hx₁_sa, hx₂_sa] using congrArg star h12
  have hx₁_sq : 0 ≤ x₁ * x₁ := by simpa only [hx₁_sa] using star_mul_self_nonneg x₁
  have hx₂_sq : 0 ≤ x₂ * x₂ := by simpa only [hx₂_sa] using star_mul_self_nonneg x₂
  have hx₁_4 : 0 ≤ (x₁ * x₁) * (x₁ * x₁) := by
    simpa only [hx₁_sq.isSelfAdjoint.star_eq] using star_mul_self_nonneg (x₁ * x₁)
  have hx₂_4 : 0 ≤ (x₂ * x₂) * (x₂ * x₂) := by
    simpa only [hx₂_sq.isSelfAdjoint.star_eq] using star_mul_self_nonneg (x₂ * x₂)
  have hsum_nn : 0 ≤ x₁ + x₂ := add_nonneg hx₁ hx₂
  have hsum_sq : 0 ≤ (x₁ + x₂) * (x₁ + x₂) := by
    simpa only [hsum_nn.isSelfAdjoint.star_eq] using star_mul_self_nonneg (x₁ + x₂)
  have heq₁ : CuntzSemigroup.ofLevelOne x₁ hx₁ =
      CuntzSemigroup.ofLevelOne ((x₁ * x₁) * (x₁ * x₁)) hx₁_4 :=
    (CuntzSemigroup.ofLevelOne_eq_ofLevelOne_iff hx₁ hx₁_4).mpr
      ((CStarAlgebra.cuntzEquiv_mul_self hx₁).trans (CStarAlgebra.cuntzEquiv_mul_self hx₁_sq))
  have heq₂ : CuntzSemigroup.ofLevelOne x₂ hx₂ =
      CuntzSemigroup.ofLevelOne ((x₂ * x₂) * (x₂ * x₂)) hx₂_4 :=
    (CuntzSemigroup.ofLevelOne_eq_ofLevelOne_iff hx₂ hx₂_4).mpr
      ((CStarAlgebra.cuntzEquiv_mul_self hx₂).trans (CStarAlgebra.cuntzEquiv_mul_self hx₂_sq))
  have heq_s : CuntzSemigroup.ofLevelOne (x₁ + x₂) hsum_nn =
      CuntzSemigroup.ofLevelOne ((x₁ + x₂) * (x₁ + x₂)) hsum_sq :=
    (CuntzSemigroup.ofLevelOne_eq_ofLevelOne_iff hsum_nn hsum_sq).mpr
      (CStarAlgebra.cuntzEquiv_mul_self hsum_nn)
  rw [heq₁, heq₂, heq_s, CuntzSemigroup.ofLevelOne_def, CuntzSemigroup.ofLevelOne_def,
    ← CuntzSemigroup.mk_blockSum, CuntzSemigroup.ofLevelOne_def, CuntzSemigroup.mk_le_mk_iff]
  intro ε hε
  let V : CStarMatrix (Fin (1 + 1)) (Fin 1) A :=
    CStarMatrix.ofMatrix (Matrix.of fun i _ ↦ if i.1 = 0 then x₁ else x₂)
  let Smat : CStarMatrix (Fin 1) (Fin 1) A :=
    CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ (x₁ + x₂) * (x₁ + x₂))
  let Bmat : CStarMatrix (Fin (1 + 1)) (Fin (1 + 1)) A :=
    ((MatrixPositive.ofLevelOne ((x₁ * x₁) * (x₁ * x₁)) hx₁_4).blockSum
      (MatrixPositive.ofLevelOne ((x₂ * x₂) * (x₂ * x₂)) hx₂_4)).mat
  have hprod : V * Smat * V.conjTranspose - Bmat = 0 := by
    have hsq_sum : (x₁ + x₂) * (x₁ + x₂) = x₁ * x₁ + x₂ * x₂ := by
      rw [add_mul, mul_add, mul_add, h12, h21, add_zero, zero_add]
    ext i j
    have hmat_eq : ∀ r s : Fin 2, Bmat r s =
        if r = s then (if r = 0 then x₁ * x₁ * (x₁ * x₁) else x₂ * x₂ * (x₂ * x₂)) else 0 := by
      let m₁ : Matrix (Fin 1) (Fin 1) A :=
        CStarMatrix.ofMatrix.symm (MatrixPositive.ofLevelOne (x₁ * x₁ * (x₁ * x₁)) hx₁_4).mat
      let m₂ : Matrix (Fin 1) (Fin 1) A :=
        CStarMatrix.ofMatrix.symm (MatrixPositive.ofLevelOne (x₂ * x₂ * (x₂ * x₂)) hx₂_4).mat
      have hb00 : Bmat 0 0 = x₁ * x₁ * (x₁ * x₁) := by
        change Matrix.finBlockDiag m₁ m₂ (Fin.castAdd 1 (0 : Fin 1)) (Fin.castAdd 1 (0 : Fin 1)) = _
        rw [Matrix.finBlockDiag_castAdd_castAdd]; rfl
      have hb01 : Bmat 0 1 = 0 := by
        change Matrix.finBlockDiag m₁ m₂ (Fin.castAdd 1 (0 : Fin 1)) (Fin.natAdd 1 (0 : Fin 1)) = 0
        exact Matrix.finBlockDiag_castAdd_natAdd m₁ m₂ (0 : Fin 1) (0 : Fin 1)
      have hb10 : Bmat 1 0 = 0 := by
        change Matrix.finBlockDiag m₁ m₂ (Fin.natAdd 1 (0 : Fin 1)) (Fin.castAdd 1 (0 : Fin 1)) = 0
        exact Matrix.finBlockDiag_natAdd_castAdd m₁ m₂ (0 : Fin 1) (0 : Fin 1)
      have hb11 : Bmat 1 1 = x₂ * x₂ * (x₂ * x₂) := by
        change Matrix.finBlockDiag m₁ m₂ (Fin.natAdd 1 (0 : Fin 1)) (Fin.natAdd 1 (0 : Fin 1)) = _
        rw [Matrix.finBlockDiag_natAdd_natAdd]; rfl
      intro r s
      fin_cases r <;> fin_cases s <;> simp [hb00, hb01, hb10, hb11]
    change (V * Smat * V.conjTranspose) i j - Bmat i j = 0
    rw [hmat_eq i j]
    fin_cases i <;> fin_cases j <;>
      simp only [V, Smat, CStarMatrix.mul_apply,
        CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
        Fin.sum_univ_one, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, ↓reduceIte,
        one_ne_zero, zero_ne_one, hsq_sum, hx₁_sa, hx₂_sa, sub_zero]
    · rw [mul_add, add_mul, show x₁ * (x₂ * x₂) * x₁ = (x₁ * x₂) * (x₂ * x₁) by noncomm_ring,
        h12, h21, mul_zero, add_zero, sub_eq_zero]; noncomm_ring
    · rw [mul_add, add_mul, show x₁ * (x₁ * x₁) * x₂ = x₁ * x₁ * (x₁ * x₂) by noncomm_ring,
        show x₁ * (x₂ * x₂) * x₂ = (x₁ * x₂) * (x₂ * x₂) by noncomm_ring, h12, mul_zero, zero_mul,
        add_zero]
    · rw [mul_add, add_mul, show x₂ * (x₁ * x₁) * x₁ = (x₂ * x₁) * (x₁ * x₁) by noncomm_ring,
        show x₂ * (x₂ * x₂) * x₁ = x₂ * x₂ * (x₂ * x₁) by noncomm_ring, h21, zero_mul, mul_zero,
        add_zero]
    · rw [mul_add, add_mul, show x₂ * (x₁ * x₁) * x₂ = (x₂ * x₁) * (x₁ * x₂) by noncomm_ring,
        h21, zero_mul, zero_add, sub_eq_zero]; noncomm_ring
  simp only [MatrixPositive.size_blockSum, MatrixPositive.size_ofLevelOne,
    MatrixPositive.mat_ofLevelOne]
  refine ⟨V, ?_⟩
  change ‖V * Smat * V.conjTranspose - Bmat‖ < ε; rw [hprod, norm_zero]; exact hε

private lemma halving_of_two_quasispectrum {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hS : CStarAlgebra.IsSimpleCStarAlgebra A) {y : A} (hy : 0 ≤ y)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ quasispectrum ℝ y) (ht₂ : t₂ ∈ quasispectrum ℝ y)
    (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0) (ht₁₂ : t₁ ≠ t₂) :
    ∃ (a₀ : A) (ha₀ : 0 ≤ a₀), a₀ ≠ 0 ∧
      2 • CuntzSemigroup.ofLevelOne a₀ ha₀ ≤ CuntzSemigroup.ofLevelOne y hy := by
  obtain ⟨s₁, s₂, hs₁, hs₂, hs₁_pos, hlt⟩ :
      ∃ s₁ s₂ : ℝ, s₁ ∈ quasispectrum ℝ y ∧ s₂ ∈ quasispectrum ℝ y ∧ 0 < s₁ ∧ s₁ < s₂ := by
    have h₁_nn := quasispectrum_nonneg_of_nonneg y hy t₁ ht₁
    have h₂_nn := quasispectrum_nonneg_of_nonneg y hy t₂ ht₂
    rcases lt_or_gt_of_ne ht₁₂ with h | h
    · exact ⟨t₁, t₂, ht₁, ht₂, lt_of_le_of_ne h₁_nn ht₁0.symm, h⟩
    · exact ⟨t₂, t₁, ht₂, ht₁, lt_of_le_of_ne h₂_nn ht₂0.symm, h⟩
  let μ : ℝ := (s₁ + s₂) / 2
  let r : ℝ := min (s₁ / 2) ((s₂ - s₁) / 2)
  have hr_pos : 0 < r := lt_min (half_pos hs₁_pos) (by linarith)
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  let f₁ : ℝ → ℝ := fun t ↦ max (r - |t - s₁|) 0
  let f₂ : ℝ → ℝ := CStarAlgebra.cutFun μ
  have hf₁_c : Continuous f₁ :=
    (continuous_const.sub (continuous_id.sub continuous_const).abs).max continuous_const
  have hf₂_c : Continuous f₂ := CStarAlgebra.continuous_cutFun μ
  have hf₁0 : f₁ 0 = 0 := by
    dsimp [f₁]; rw [zero_sub, abs_neg, abs_of_pos hs₁_pos]
    exact max_eq_right (by linarith [min_le_left (s₁ / 2) ((s₂ - s₁) / 2)])
  have hf₂0 : f₂ 0 = 0 := CStarAlgebra.cutFun_zero_of_nonneg hμ_pos.le
  have hf_mul (t : ℝ) : f₁ t * f₂ t = 0 := by
    by_cases ht : t ≤ μ
    · rw [show f₂ t = 0 from max_eq_right (by linarith), mul_zero]
    · push Not at ht
      have h1 : f₁ t = 0 := by
        dsimp [f₁]; rw [abs_of_nonneg (by dsimp [μ] at ht; linarith)]
        exact max_eq_right (by dsimp [μ] at ht; linarith [min_le_right (s₁ / 2) ((s₂ - s₁) / 2)])
      rw [h1, zero_mul]
  have hf_sum_le (t : ℝ) (ht0 : 0 ≤ t) : f₁ t + f₂ t ≤ t := by
    by_cases ht : t ≤ μ
    · rw [show f₂ t = 0 from max_eq_right (by linarith), add_zero]; dsimp [f₁]
      refine max_le ?_ ht0
      have hr1 : r ≤ s₁ / 2 := min_le_left _ _
      by_cases hts : t ≤ s₁
      · rw [abs_of_nonpos (by linarith)]; linarith
      · push Not at hts; rw [abs_of_nonneg (by linarith)]; linarith [abs_nonneg (t - s₁)]
    · push Not at ht
      have h1 : f₁ t = 0 := by
        dsimp [f₁]; rw [abs_of_nonneg (by dsimp [μ] at ht; linarith)]
        exact max_eq_right (by dsimp [μ] at ht; linarith [min_le_right (s₁ / 2) ((s₂ - s₁) / 2)])
      rw [h1, zero_add]; dsimp [f₂]
      rw [CStarAlgebra.cutFun_apply, max_eq_left (by linarith)]; linarith
  let x₁ : A := cfcₙ f₁ y
  let x₂ : A := cfcₙ f₂ y
  have hy_sa : IsSelfAdjoint y := hy.isSelfAdjoint
  have hx₁_nn : 0 ≤ x₁ := cfcₙ_nonneg fun _ _ ↦ le_max_right _ _
  have hx₂_nn : 0 ≤ x₂ := cfcₙ_nonneg fun t _ ↦ CStarAlgebra.cutFun_nonneg μ t
  have hx₁0 : x₁ ≠ 0 := fun h0 ↦ by
    have hle := (norm_cfcₙ_le_iff f₁ y 0 hf₁_c.continuousOn hf₁0 hy_sa).mp
      (by rw [show cfcₙ f₁ y = x₁ from rfl, h0, norm_zero]) s₁ hs₁
    rw [show f₁ s₁ = r by simp [f₁, max_eq_left hr_pos.le], Real.norm_of_nonneg hr_pos.le] at hle
    linarith
  have hx₂0 : x₂ ≠ 0 := fun h0 ↦ by
    have hle := (norm_cfcₙ_le_iff f₂ y 0 hf₂_c.continuousOn hf₂0 hy_sa).mp
      (by rw [show cfcₙ f₂ y = x₂ from rfl, h0, norm_zero]) s₂ hs₂
    have hval : f₂ s₂ = (s₂ - s₁) / 2 := by
      dsimp [f₂, μ]; rw [CStarAlgebra.cutFun_apply, max_eq_left (by linarith)]; ring
    rw [hval, Real.norm_of_nonneg (by linarith)] at hle; linarith
  have hx₁₂ : x₁ * x₂ = 0 := by
    dsimp [x₁, x₂]
    rw [← cfcₙ_mul f₁ f₂ y hf₁_c.continuousOn hf₁0 hf₂_c.continuousOn hf₂0]
    simp [hf_mul]
  have hsum_le_y : x₁ + x₂ ≤ y := by
    dsimp [x₁, x₂]
    rw [← cfcₙ_add f₁ f₂ y hf₁_c.continuousOn hf₁0 hf₂_c.continuousOn hf₂0]
    conv_rhs => rw [← cfcₙ_id' ℝ y hy_sa]
    exact cfcₙ_mono (fun t ht ↦ hf_sum_le t (quasispectrum_nonneg_of_nonneg y hy t ht))
      (hf₁_c.add hf₂_c).continuousOn continuousOn_id (by simp [hf₁0, hf₂0]) rfl
  obtain ⟨z, hz0⟩ := exists_mul_mul_ne_zero_of_isSimple hS hx₁0 hx₂0
  let u : A := x₁ * z * x₂
  let a₀ : A := u * star u
  have ha₀ : 0 ≤ a₀ := by simpa only [star_star] using star_mul_self_nonneg (star u)
  have ha₀0 : a₀ ≠ 0 := fun h0 ↦ hz0 <| norm_eq_zero.mp <| by
    have hn := CStarRing.norm_self_mul_star (x := u)
    rw [show u * star u = a₀ from rfl, h0, norm_zero] at hn; nlinarith [norm_nonneg u]
  have ha₀_x₁ : CStarAlgebra.CuntzSubequiv a₀ x₁ := by
    have heq : a₀ = x₁ * ((z * x₂) * star (z * x₂)) * x₁ := by
      simp only [a₀, u, star_mul, hx₁_nn.isSelfAdjoint.star_eq, hx₂_nn.isSelfAdjoint.star_eq]
      noncomm_ring
    exact heq ▸ cuntzSubequiv_mul_self_star_sandwich hx₁_nn (z * x₂)
  have ha₀_x₂ : CStarAlgebra.CuntzSubequiv a₀ x₂ := by
    have heq : star u * u = x₂ * ((star z * x₁) * star (star z * x₁)) * x₂ := by
      simp only [u, star_mul, star_star, hx₁_nn.isSelfAdjoint.star_eq, hx₂_nn.isSelfAdjoint.star_eq]
      noncomm_ring
    exact (CStarAlgebra.cuntzEquiv_star_mul_self_comm u).subequiv_right.trans
      (heq ▸ cuntzSubequiv_mul_self_star_sandwich hx₂_nn (star z * x₁))
  refine ⟨a₀, ha₀, ha₀0, ?_⟩
  calc 2 • CuntzSemigroup.ofLevelOne a₀ ha₀
      = CuntzSemigroup.ofLevelOne a₀ ha₀ + CuntzSemigroup.ofLevelOne a₀ ha₀ := two_nsmul _
    _ ≤ CuntzSemigroup.ofLevelOne x₁ hx₁_nn + CuntzSemigroup.ofLevelOne x₂ hx₂_nn :=
        add_le_add ((CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff ha₀ hx₁_nn).mpr ha₀_x₁)
          ((CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff ha₀ hx₂_nn).mpr ha₀_x₂)
    _ ≤ CuntzSemigroup.ofLevelOne (x₁ + x₂) (add_nonneg hx₁_nn hx₂_nn) :=
        ofLevelOne_add_le_of_mul_eq_zero hx₁_nn hx₂_nn hx₁₂
    _ ≤ CuntzSemigroup.ofLevelOne y hy :=
        (CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff (add_nonneg hx₁_nn hx₂_nn) hy).mpr
          (.of_le (add_nonneg hx₁_nn hx₂_nn) hsum_le_y)

private lemma spectrum_corner_subset_quasispectrum {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (z : hp.corner) :
    spectrum ℝ z ⊆ quasispectrum ℝ (z : A) := by
  intro t ht
  refine spectrum_subset_quasispectrum ℝ (z : A) fun ⟨v, hv⟩ ↦ ht ?_
  let w : hp.corner := ⟨p * (↑v⁻¹ : A) * p, hp.mul_mem_corner _⟩
  have hzp_l : p * (z : A) = (z : A) := congrArg Subtype.val (one_mul z)
  have hzp_r : (z : A) * p = (z : A) := congrArg Subtype.val (mul_one z)
  have hcast : ((algebraMap ℝ hp.corner t - z : hp.corner) : A) = t • p - (z : A) := by
    rw [Algebra.algebraMap_eq_smul_one]; rfl
  have hu_eq : (v : A) = t • (1 : A) - (z : A) := by
    rwa [Algebra.algebraMap_eq_smul_one] at hv
  have hmul1 : (algebraMap ℝ hp.corner t - z) * w = 1 := Subtype.ext <| by
    change ((algebraMap ℝ hp.corner t - z : hp.corner) : A) * (p * (↑v⁻¹ : A) * p) = p
    rw [hcast]
    have h1 : (t • p - (z : A)) * p = p * (v : A) := by
      rw [hu_eq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one,
        hp.isIdempotentElem.eq, hzp_r, hzp_l]
    calc (t • p - (z : A)) * (p * (↑v⁻¹ : A) * p)
        = ((t • p - (z : A)) * p) * (↑v⁻¹ : A) * p := by noncomm_ring
      _ = p * ((v : A) * (↑v⁻¹ : A)) * p := by rw [h1]; noncomm_ring
      _ = p := by rw [v.mul_inv, mul_one, hp.isIdempotentElem.eq]
  have hmul2 : w * (algebraMap ℝ hp.corner t - z) = 1 := Subtype.ext <| by
    change (p * (↑v⁻¹ : A) * p) * ((algebraMap ℝ hp.corner t - z : hp.corner) : A) = p
    rw [hcast]
    have h2 : p * (t • p - (z : A)) = (v : A) * p := by
      rw [hu_eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul,
        hp.isIdempotentElem.eq, hzp_l, hzp_r]
    calc (p * (↑v⁻¹ : A) * p) * (t • p - (z : A))
        = p * (↑v⁻¹ : A) * (p * (t • p - (z : A))) := by noncomm_ring
      _ = p * ((↑v⁻¹ : A) * (v : A)) * p := by rw [h2]; noncomm_ring
      _ = p := by rw [v.inv_mul, mul_one, hp.isIdempotentElem.eq]
  exact ⟨⟨algebraMap ℝ hp.corner t - z, w, hmul1, hmul2⟩, rfl⟩

private lemma exists_fin_mul_proj_mul_eq_one_simple {A : Type*} [CStarAlgebra A]
    (hS : CStarAlgebra.IsSimpleCStarAlgebra A) {p : A} (hp0 : p ≠ 0) :
    ∃ (k : ℕ) (gx gy : Fin k → A), ∑ i : Fin k, gx i * p * gy i = 1 := by
  classical
  have _ : Nontrivial A := hS.1
  let M : Submodule ℂ A := closedMulSpanSubmodule {p}
  have hmul_M : ∀ {u : A}, u ∈ M → ∀ v : A, u * v ∈ M := fun {u} hu v ↦
    Submodule.span_induction
      (fun _ ⟨x, b, hb, y, hy⟩ ↦
        Submodule.subset_span ⟨x, b, hb, y * v, by rw [← hy]; noncomm_ring⟩)
      (by simp) (fun a b _ _ ha hb ↦ by rw [add_mul]; exact M.add_mem ha hb)
      (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact M.smul_mem c ha) hu
  let I : TwoSidedIdeal A := closedMulSpanIdeal {p}
  have hpI : p ∈ I := mem_closedMulSpanIdeal (Set.mem_singleton p)
  have hItop : I = ⊤ :=
    ((CStarAlgebra.isSimpleCStarAlgebra_iff A).mp hS |>.2 I
      (isClosed_closedMulSpanIdeal {p})).resolve_left fun hbot ↦
        hp0 (by rwa [hbot, TwoSidedIdeal.mem_bot] at hpI)
  have h1_clos : (1 : A) ∈ closure (M : Set A) := by
    have h1I : (1 : A) ∈ (I : Set A) := by rw [hItop]; trivial
    rwa [coe_closedMulSpanIdeal] at h1I
  obtain ⟨u, huM, hdist⟩ := Metric.mem_closure_iff.mp h1_clos 1 zero_lt_one
  rw [dist_eq_norm] at hdist
  obtain ⟨v, hv⟩ := isUnit_one_sub_of_norm_lt_one hdist
  have huv : u * (↑v⁻¹ : A) = 1 := by
    have hv_eq : (v : A) = u := by rw [hv, sub_sub_cancel]
    calc u * (↑v⁻¹ : A) = (v : A) * (↑v⁻¹ : A) := by rw [hv_eq]
      _ = 1 := v.mul_inv
  have h1M : (1 : A) ∈ M := by rw [← huv]; exact hmul_M huM (↑v⁻¹ : A)
  dsimp [M, closedMulSpanSubmodule] at h1M
  obtain ⟨cf, hcf_supp, hsum1⟩ := Submodule.mem_span_set.mp h1M
  let s : Finset A := cf.support
  have hsG' : ∀ z : s, ∃ x y : A, x * p * y = z := fun z ↦ by
    obtain ⟨x, b, hb, y, hxy⟩ := hcf_supp z.2
    rw [Set.mem_singleton_iff.mp hb] at hxy; exact ⟨x, y, hxy⟩
  choose fx fy hfxy using hsG'
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, fun i ↦ cf (e i).1 • fx (e i), fun i ↦ fy (e i), ?_⟩
  dsimp only
  rw [e.sum_comp (fun z : s ↦ (cf z.1 • fx z) * p * fy z)]
  refine (Finset.sum_congr rfl fun z _ ↦ by
    rw [smul_mul_assoc, smul_mul_assoc, hfxy z]).trans ?_
  rw [Finset.sum_coe_sort s (fun w ↦ cf w • w)]
  exact hsum1

private lemma finiteDimensional_of_minimal_projection {A : Type*} [CStarAlgebra A]
    (hS : CStarAlgebra.IsSimpleCStarAlgebra A) {p : A} (hp0 : p ≠ 0)
    (hmin : ∀ w : A, ∃ c : ℂ, p * w * p = c • p) :
    FiniteDimensional ℂ A := by
  classical
  obtain ⟨k, gx, gy, h1_eq⟩ := exists_fin_mul_proj_mul_eq_one_simple hS hp0
  choose fc hfc using hmin
  let S : Finset A := Finset.image (fun q : Fin k × Fin k ↦ gx q.1 * p * gy q.2) Finset.univ
  let N : Submodule ℂ A := Submodule.span ℂ (S : Set A)
  have hmem_N (a : A) : a ∈ N := by
    have ha_eq : a = ∑ i : Fin k, ∑ j : Fin k,
        fc (gy i * a * gx j) • (gx i * p * gy j) := by
      have h1a1 : a = (∑ i : Fin k, gx i * p * gy i) * a * (∑ j : Fin k, gx j * p * gy j) := by
        rw [h1_eq, one_mul, mul_one]
      conv_lhs => rw [h1a1]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmid : (gx i * p * gy i) * a * (gx j * p * gy j) =
          gx i * (p * (gy i * a * gx j) * p) * gy j := by noncomm_ring
      rw [hmid, hfc (gy i * a * gx j), mul_smul_comm, smul_mul_assoc]
    rw [ha_eq]
    exact Submodule.sum_mem N fun i _ ↦ Submodule.sum_mem N fun j _ ↦
      Submodule.smul_mem N _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)))
  exact Module.Finite.of_fg_top ⟨S, le_antisymm le_top fun a _ ↦ hmem_N a⟩

private lemma exists_pos_two_nsmul_le_of_not_finiteDimensional {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (hS : CStarAlgebra.IsSimpleCStarAlgebra A)
    (hInf : ¬ FiniteDimensional ℂ A) {d : A} (hd : 0 ≤ d) (hd0 : d ≠ 0) :
    ∃ (a₀ : A) (ha₀ : 0 ≤ a₀), a₀ ≠ 0 ∧
      2 • CuntzSemigroup.ofLevelOne a₀ ha₀ ≤ CuntzSemigroup.ofLevelOne d hd := by
  by_cases hSpec : ∃ y : A, 0 ≤ y ∧ y ≠ 0 ∧ CStarAlgebra.CuntzSubequiv y d ∧
      ∃ t₁ ∈ quasispectrum ℝ y, ∃ t₂ ∈ quasispectrum ℝ y, t₁ ≠ 0 ∧ t₂ ≠ 0 ∧ t₁ ≠ t₂
  · obtain ⟨y, hy, _, hyd, t₁, ht₁, t₂, ht₂, ht₁0, ht₂0, ht₁₂⟩ := hSpec
    obtain ⟨a₀, ha₀, ha₀0, hle⟩ := halving_of_two_quasispectrum hS hy ht₁ ht₂ ht₁0 ht₂0 ht₁₂
    exact ⟨a₀, ha₀, ha₀0,
      hle.trans ((CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff hy hd).mpr hyd)⟩
  · exfalso; apply hInf; push Not at hSpec
    have hd_sa : IsSelfAdjoint d := hd.isSelfAdjoint
    have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    obtain ⟨td, htd, htd_norm⟩ :=
      (NonUnitalIsometricContinuousFunctionalCalculus.isGreatest_norm_quasispectrum
        (𝕜 := ℝ) d hd_sa).1
    have htd_eq : td = ‖d‖ := by
      simpa only [Real.norm_of_nonneg (quasispectrum_nonneg_of_nonneg d hd td htd)] using htd_norm
    have hd_spec : ∀ t ∈ quasispectrum ℝ d, t = 0 ∨ t = ‖d‖ := fun t ht ↦ by
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · exact Or.inr
          ((hSpec d hd hd0 (.refl hd) t ht td htd ht0 (htd_eq ▸ hd_norm_pos.ne')).trans htd_eq)
    let p : A := (‖d‖⁻¹ : ℝ) • d
    have hp_nn : 0 ≤ p := smul_nonneg (inv_nonneg.mpr hd_norm_pos.le) hd
    have hp0 : p ≠ 0 := fun h0 ↦ hd0 <| by
      rw [show d = ‖d‖ • p by dsimp [p]; rw [smul_smul, mul_inv_cancel₀ hd_norm_pos.ne', one_smul],
        h0, smul_zero]
    have hp_proj : IsStarProjection p := by
      refine ⟨?_, hp_nn.isSelfAdjoint⟩
      have hcfc : p = cfcₙ (fun t : ℝ ↦ ‖d‖⁻¹ * t) d := by
        dsimp [p]; rw [cfcₙ_const_mul_id ‖d‖⁻¹ d hd_sa]
      rw [IsIdempotentElem, hcfc,
        ← cfcₙ_mul (fun t : ℝ ↦ ‖d‖⁻¹ * t) (fun t : ℝ ↦ ‖d‖⁻¹ * t) d
          (continuous_const.mul continuous_id).continuousOn (by simp)
          (continuous_const.mul continuous_id).continuousOn (by simp)]
      refine cfcₙ_congr fun t ht ↦ ?_
      rcases hd_spec t ht with rfl | rfl <;> simp [inv_mul_cancel₀ hd_norm_pos.ne']
    have hpd_equiv : CStarAlgebra.CuntzEquiv p d := by
      let c : ℂ := (Real.sqrt ‖d‖ : ℂ)
      have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd_norm_pos).ne'
      have hd_eq : (‖c‖ ^ 2 : ℝ) • p = d := by
        dsimp [c, p]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hd_norm_pos.le, smul_smul, mul_inv_cancel₀ hd_norm_pos.ne', one_smul]
      exact hd_eq ▸ CStarAlgebra.cuntzEquiv_norm_sq_smul hp_nn hc0
    have _ : Nontrivial hp_proj.corner := (isSimpleCStarAlgebra_corner hp_proj hp0 hS).1
    have hsa_scalar : ∀ h : hp_proj.corner, IsSelfAdjoint h →
        ∃ r : ℝ, h = r • (1 : hp_proj.corner) := fun h hh ↦ by
      let s : ℝ := ‖h‖ + 1
      let z : hp_proj.corner := h + s • (1 : hp_proj.corner)
      have hneg : 0 ≤ h + ‖h‖ • (1 : hp_proj.corner) := by
        have h1 : -(‖h‖ • (1 : hp_proj.corner)) ≤ h := by
          have h1' := hh.neg.le_algebraMap_norm_self
          rw [norm_neg, Algebra.algebraMap_eq_smul_one] at h1'
          exact neg_le.mp h1'
        exact neg_le_iff_add_nonneg.mp h1
      have h1z : (1 : hp_proj.corner) ≤ z := by
        dsimp [z, s]; rw [add_smul, one_smul, ← add_assoc]
        exact le_add_of_nonneg_left hneg
      have hz_nn : 0 ≤ z := zero_le_one.trans h1z
      have hz_pos : IsStrictlyPositive z :=
        (IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩).of_le h1z
      have hzA_nn : 0 ≤ (z : A) := hz_nn
      have hzA0 : (z : A) ≠ 0 := fun h0 ↦ one_ne_zero (α := hp_proj.corner) <|
        le_antisymm (h1z.trans_eq (Subtype.ext h0)) zero_le_one
      have hz_d : CStarAlgebra.CuntzSubequiv (z : A) d := by
        let Mz : ℝ := ‖z‖ + 1
        have hMz_pos : 0 < Mz := by dsimp [Mz]; positivity
        have hz_le : z ≤ Mz • (1 : hp_proj.corner) :=
          (hz_nn.isSelfAdjoint.le_algebraMap_norm_self.trans_eq
            (Algebra.algebraMap_eq_smul_one _)).trans
            (smul_le_smul_of_nonneg_right (by dsimp [Mz]; linarith) zero_le_one)
        let cz : ℂ := (Real.sqrt Mz : ℂ)
        have hcz0 : cz ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hMz_pos).ne'
        have hcz_sq : ‖cz‖ ^ 2 = Mz := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hMz_pos.le]
        exact (CStarAlgebra.CuntzSubequiv.of_le hzA_nn (hcz_sq ▸ (hz_le : (z : A) ≤ Mz • p))).trans
          (((CStarAlgebra.cuntzEquiv_norm_sq_smul hp_nn hcz0).subequiv_right).trans
            hpd_equiv.subequiv_left)
      obtain ⟨lam₀, hlam₀⟩ :=
        ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) z hz_nn.isSelfAdjoint
      have hspec_pos :=
        (CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mp hz_pos).2
      have hconst : ∀ t ∈ spectrum ℝ z, t = lam₀ := fun t ht ↦
        hSpec (z : A) hzA_nn hzA0 hz_d t (spectrum_corner_subset_quasispectrum hp_proj z ht)
          lam₀ (spectrum_corner_subset_quasispectrum hp_proj z hlam₀)
          (hspec_pos t ht).ne' (hspec_pos lam₀ hlam₀).ne'
      have hz_eq : z = lam₀ • (1 : hp_proj.corner) := by
        calc z = cfc (fun t : ℝ ↦ t) z := (cfc_id' ℝ z hz_nn.isSelfAdjoint).symm
          _ = cfc (fun _ : ℝ ↦ lam₀) z := cfc_congr fun t ht ↦ hconst t ht
          _ = algebraMap ℝ hp_proj.corner lam₀ := cfc_const lam₀ z hz_nn.isSelfAdjoint
          _ = lam₀ • (1 : hp_proj.corner) := Algebra.algebraMap_eq_smul_one lam₀
      exact ⟨lam₀ - s, by rw [sub_smul, ← hz_eq]; dsimp [z]; abel⟩
    refine finiteDimensional_of_minimal_projection hS hp0 fun w ↦ ?_
    let wc : hp_proj.corner := ⟨p * w * p, hp_proj.mul_mem_corner w⟩
    obtain ⟨r₁, hr₁⟩ := hsa_scalar (ℜ wc : hp_proj.corner) (ℜ wc).2
    obtain ⟨r₂, hr₂⟩ := hsa_scalar (ℑ wc : hp_proj.corner) (ℑ wc).2
    refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), ?_⟩
    have hval := congrArg Subtype.val (realPart_add_I_smul_imaginaryPart wc)
    rw [hr₁, hr₂] at hval
    have hcoe : (r₁ • (1 : hp_proj.corner) : hp_proj.corner).1 = (r₁ : ℂ) • p := by
      change (r₁ : ℝ) • p = (r₁ : ℂ) • p
      exact (Complex.coe_smul r₁ p).symm
    have hcoe2 : (Complex.I • (r₂ • (1 : hp_proj.corner) : hp_proj.corner) : hp_proj.corner).1 =
        (Complex.I * (r₂ : ℂ)) • p := by
      change Complex.I • ((r₂ : ℝ) • p) = (Complex.I * (r₂ : ℂ)) • p
      rw [← Complex.coe_smul, smul_smul]
    change (r₁ • (1 : hp_proj.corner) : hp_proj.corner).1 +
        (Complex.I • (r₂ • (1 : hp_proj.corner) : hp_proj.corner) : hp_proj.corner).1 =
        p * w * p at hval
    rw [hcoe, hcoe2, ← add_smul] at hval
    exact hval.symm

/-- Glimm $m$-halving in an infinite-dimensional simple unital $C^*$-algebra $A$: for every
$m \in \mathbb{N}$ and every nonzero $d \in A_+$, there exists a nonzero $a_0 \in A_+$ with
$m \langle a_0 \rangle \le \langle d \rangle$ in $\mathrm{W}(A)$. -/
theorem exists_pos_nsmul_le_of_not_finiteDimensional {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hS : CStarAlgebra.IsSimpleCStarAlgebra A)
    (hInf : ¬ FiniteDimensional ℂ A) (m : ℕ) {d : A} (hd : 0 ≤ d) (hd0 : d ≠ 0) :
    ∃ (a₀ : A) (ha₀ : 0 ≤ a₀), a₀ ≠ 0 ∧
      m • CuntzSemigroup.ofLevelOne a₀ ha₀ ≤ CuntzSemigroup.ofLevelOne d hd := by
  have hpow : ∀ (r : ℕ) {b : A} (hb : 0 ≤ b), b ≠ 0 →
      ∃ (a₀ : A) (ha₀ : 0 ≤ a₀), a₀ ≠ 0 ∧
        (2 ^ r) • CuntzSemigroup.ofLevelOne a₀ ha₀ ≤ CuntzSemigroup.ofLevelOne b hb := by
    intro r; induction r with
    | zero => intro b hb hb0; exact ⟨b, hb, hb0, by simp⟩
    | succ r ih =>
      intro b hb hb0
      obtain ⟨c, hc, hc0, hcb⟩ := ih hb hb0
      obtain ⟨a₀, ha₀, ha₀0, hac⟩ :=
        exists_pos_two_nsmul_le_of_not_finiteDimensional hS hInf hc hc0
      exact ⟨a₀, ha₀, ha₀0, by
        rw [pow_succ, mul_smul]; exact (nsmul_le_nsmul_right hac (2 ^ r)).trans hcb⟩
  obtain ⟨a₀, ha₀, ha₀0, h2m⟩ := hpow m hd hd0
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.lt_two_pow_self (n := m)).le
  refine ⟨a₀, ha₀, ha₀0, (?_ : m • _ ≤ (2 ^ m) • _).trans h2m⟩
  rw [hk, add_smul]; exact le_add_of_nonneg_right (CuntzSemigroup.zero_le _)

end SimplicityAndHalving

end Papers.arxiv_2101_09881
