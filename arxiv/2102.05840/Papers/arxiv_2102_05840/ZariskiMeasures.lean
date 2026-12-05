module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangang Ma, "Sequential convergence on the
   space of Borel measures", arXiv:2102.05840, https://arxiv.org/abs/2102.05840. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.NoetherianSpace
public import Papers.arxiv_2102_05840.TotalVariation

import PaperLib.FieldTheory.IsAlgClosed.Nullstellensatz
import PaperLib.MeasureTheory.Measure.NoetherianBorelMeasure
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.FieldTheory.Finite.Basic

/-!
# Borel Measures on Affine and Projective Zariski Spaces

This module formalizes in Lean under standard Lean axioms the Zariski-space measure-theoretic
results from Sections 4 and 5 of Liangang Ma, *Sequential convergence on the space of Borel
measures* (`arXiv:2102.05840`):

1. **Affine and projective Zariski topologies**: `projectiveZariskiTopology` on
   `ℙ_K^n = Projectivization K (Fin (n + 1) → K)`, closedness of homogeneous projective zero loci
   (`isClosed_projectiveZeroLocus`, and `isClosed_projectiveZariskiTopology_iff_exists_homogeneous`
   over infinite fields), `T₁` separation (`t1Space_projectiveZariskiTopology`), preirreducibility
   over algebraically closed fields (`preirreducibleSpace_zariskiTopology`,
   `preirreducibleSpace_projectiveZariskiTopology`), and Noetherianity
   (`noetherianSpace_zariskiTopology`, `noetherianSpace_projectiveZariskiTopology`).
2. **Repaired Corollary 4.7 (`\label{cor1}`, `main.tex:780-790`)**: over any uncountable
   algebraically closed field `K` and `n ≥ 2`, both `𝔸_K^n` and `ℙ_K^n` admit Borel probability
   measures converging on all Zariski open and Zariski closed sets while failing setwise
   convergence (`zariski_affine_not_tendstoSetwise_of_uncountable`,
   `zariski_projective_not_tendstoSetwise_of_uncountable`), witnessed on `𝔸_ℂ²` and `ℙ_ℂ²`
   (`zariski_affine_complex_witness`, `zariski_projective_complex_witness`), together with the
   projective countable-field counterexample
   `erratum_zariski_projective_countable_algClosed_counterexample` over `AlgebraicClosure (ZMod 2)`.
3. **Formal disproofs of Proposition 4.8 (`\label{pro1}`, `main.tex:803-813`)**: over every
   algebraically closed field `K`, `𝔸_K^n` and `ℙ_K^n` are preirreducible, so every continuous
   real-valued function is constant and every sequence of Borel probability measures converges
   weakly
   to every Borel probability measure (`prop48_zariski_affine_tendstoWeak_always`,
   `prop48_zariski_projective_tendstoWeak_always`, with non-vacuity witness
   `prop48_hypotheses_nonempty`).
4. **Formal disproofs of Proposition 5.8 (`main.tex:1113-1123`)**: over every algebraically closed
   field `K` and `n ≥ 2`, `𝔸_K^n` and `ℙ_K^n` are non-metrizable Noetherian spaces, so uniform
   convergence of Borel probability measures on all Zariski closed sets implies total variation
   convergence (`prop58_zariski_affine_tendstoTV_of_uniform_closed`,
   `prop58_zariski_projective_tendstoTV_of_uniform_closed`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2102_05840

/-! ### 1. Affine and projective Zariski spaces -/

section ZariskiSpaces

/-- The projective Zariski topology on `ℙ_K^n = Projectivization K (Fin (n + 1) → K)`, defined as
the coinduced (quotient) topology from `MvPolynomial.zariskiTopology K (Fin (n + 1))` restricted
to `(Fin (n + 1) → K) \ {0}`. -/
@[expose, instance_reducible]
def projectiveZariskiTopology (K : Type*) [Field K] (n : ℕ) :
    TopologicalSpace (Projectivization K (Fin (n + 1) → K)) :=
  TopologicalSpace.coinduced
    (fun v : {v : Fin (n + 1) → K // v ≠ 0} ↦ Projectivization.mk K v.1 v.2)
    (@instTopologicalSpaceSubtype (Fin (n + 1) → K) (fun v ↦ v ≠ 0)
      (MvPolynomial.zariskiTopology K (Fin (n + 1))))

/-- Definitional formula for `projectiveZariskiTopology`. -/
theorem projectiveZariskiTopology_def (K : Type*) [Field K] (n : ℕ) :
    projectiveZariskiTopology K n =
      TopologicalSpace.coinduced
        (fun v : {v : Fin (n + 1) → K // v ≠ 0} ↦ Projectivization.mk K v.1 v.2)
        (@instTopologicalSpaceSubtype (Fin (n + 1) → K) (fun v ↦ v ≠ 0)
          (MvPolynomial.zariskiTopology K (Fin (n + 1)))) :=
  rfl

private lemma projMk_surjective (K : Type*) [Field K] (n : ℕ) :
    Function.Surjective
      (fun v : {v : Fin (n + 1) → K // v ≠ 0} ↦ Projectivization.mk K v.1 v.2) :=
  fun x ↦ ⟨⟨x.rep, x.rep_ne_zero⟩, x.mk_rep⟩

private lemma projMk_continuous (K : Type*) [Field K] (n : ℕ) :
    @Continuous {v : Fin (n + 1) → K // v ≠ 0} (Projectivization K (Fin (n + 1) → K))
      (@instTopologicalSpaceSubtype (Fin (n + 1) → K) (fun v ↦ v ≠ 0)
        (MvPolynomial.zariskiTopology K (Fin (n + 1))))
      (projectiveZariskiTopology K n)
      (fun v ↦ Projectivization.mk K v.1 v.2) :=
  continuous_coinduced_rng

/-- Characterization of closed sets in `projectiveZariskiTopology K n` via affine Zariski closed
cones in `Fin (n + 1) → K`. -/
theorem isClosed_projectiveZariskiTopology_iff {K : Type*} [Field K] {n : ℕ}
    {Z : Set (Projectivization K (Fin (n + 1) → K))} :
    @IsClosed _ (projectiveZariskiTopology K n) Z ↔
      ∃ W : Set (Fin (n + 1) → K),
        @IsClosed _ (MvPolynomial.zariskiTopology K (Fin (n + 1))) W ∧
        (∀ (v : Fin (n + 1) → K) (hv : v ≠ 0), v ∈ W ↔ Projectivization.mk K v hv ∈ Z) := by
  let : TopologicalSpace (Fin (n + 1) → K) := MvPolynomial.zariskiTopology K (Fin (n + 1))
  let : TopologicalSpace (Projectivization K (Fin (n + 1) → K)) := projectiveZariskiTopology K n
  rw [← isOpen_compl_iff, projectiveZariskiTopology_def, isOpen_coinduced, preimage_compl,
    isOpen_compl_iff, isClosed_induced_iff]
  refine exists_congr fun W ↦ and_congr_right fun _ ↦ ?_
  rw [Set.ext_iff, Subtype.forall]; simp [mem_preimage]

/-- Every projective zero locus `MvPolynomial.projectiveZeroLocus K S` of a family `S` of
homogeneous polynomials is closed in `projectiveZariskiTopology K n`. -/
theorem isClosed_projectiveZeroLocus {K : Type*} [Field K] {n : ℕ}
    (S : Set (MvPolynomial (Fin (n + 1)) K)) (hS : ∀ F ∈ S, ∃ d, F.IsHomogeneous d) :
    @IsClosed (Projectivization K (Fin (n + 1) → K)) (projectiveZariskiTopology K n)
      (MvPolynomial.projectiveZeroLocus K S) := by
  rw [isClosed_projectiveZariskiTopology_iff]
  refine ⟨MvPolynomial.zeroLocus K (Ideal.span S),
    MvPolynomial.isClosed_iff_isAlgebraicSet.mpr (MvPolynomial.IsAlgebraicSet.zeroLocus _),
    fun v hv ↦ ?_⟩
  rw [MvPolynomial.zeroLocus_span, MvPolynomial.mem_projectiveZeroLocus_iff]
  refine ⟨fun h F hFS ↦ ?_, fun h F hFS ↦ ?_⟩
  · obtain ⟨d, hFd⟩ := hS F hFS; exact (hFd.mem_projectiveZeroSet_mk_iff hv).mpr (h F hFS)
  · obtain ⟨d, hFd⟩ := hS F hFS; exact (hFd.mem_projectiveZeroSet_mk_iff hv).mp (h F hFS)

private lemma aeval_homogeneousComponent_eq_zero_of_cone {K : Type*} [Field K] [Infinite K]
    {n : ℕ} {W : Set (Fin (n + 1) → K)}
    (hcone : ∀ (w : Fin (n + 1) → K) (t : K), w ∈ W → t ≠ 0 → t • w ∈ W)
    {P : MvPolynomial (Fin (n + 1)) K} (hP : ∀ w ∈ W, MvPolynomial.aeval w P = 0)
    (w : Fin (n + 1) → K) (hw : w ∈ W) (d : ℕ) :
    MvPolynomial.aeval w (MvPolynomial.homogeneousComponent d P) = 0 := by
  by_cases hd : P.totalDegree < d
  · rw [MvPolynomial.homogeneousComponent_eq_zero d P hd, map_zero]
  · rw [not_lt] at hd
    rcases eq_or_ne w 0 with rfl | hw0
    · have hpos : ∀ k ≠ 0, MvPolynomial.aeval (0 : Fin (n + 1) → K)
          (MvPolynomial.homogeneousComponent k P) = 0 := fun k hk ↦ by
        have hs := (MvPolynomial.homogeneousComponent_isHomogeneous k P).aeval_smul
          (0 : K) (0 : Fin (n + 1) → K)
        rwa [zero_smul, zero_pow hk, zero_smul] at hs
      rcases eq_or_ne d 0 with rfl | hd0
      · have h0P := hP 0 hw
        rw [← MvPolynomial.sum_homogeneousComponent P, map_sum, Finset.sum_eq_single 0] at h0P
        exacts [h0P, fun k _ hk ↦ hpos k hk, by simp]
      · exact hpos d hd0
    · let Q : Polynomial K := ∑ k ∈ Finset.range (P.totalDegree + 1),
        Polynomial.C (MvPolynomial.aeval w (MvPolynomial.homogeneousComponent k P)) *
          Polynomial.X ^ k
      have hQ_eval : ∀ t : K, Q.eval t = MvPolynomial.aeval (t • w) P := fun t ↦ by
        rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
        change (Polynomial.evalRingHom t) Q = _
        dsimp only [Q]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [(MvPolynomial.homogeneousComponent_isHomogeneous k P).aeval_smul t w, smul_eq_mul,
          mul_comm]
      have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q
        ((Set.finite_singleton (0 : K)).infinite_compl.mono fun t ht ↦ by
          rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hQ_eval t]; exact hP (t • w) (hcone w t hw ht))
      have hcoeff := congrArg (fun f : Polynomial K ↦ f.coeff d) hQ0
      have hd_mem : d ∈ Finset.range (P.totalDegree + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hd)
      simpa [Q, hd_mem] using hcoeff

/-- Over an infinite field `K`, the closed subsets of `projectiveZariskiTopology K n` are
precisely the projective zero loci of sets of homogeneous polynomials. -/
theorem isClosed_projectiveZariskiTopology_iff_exists_homogeneous {K : Type*} [Field K]
    [Infinite K] {n : ℕ} {Z : Set (Projectivization K (Fin (n + 1) → K))} :
    @IsClosed (Projectivization K (Fin (n + 1) → K)) (projectiveZariskiTopology K n) Z ↔
      ∃ S : Set (MvPolynomial (Fin (n + 1)) K),
        (∀ F ∈ S, ∃ d, F.IsHomogeneous d) ∧ Z = MvPolynomial.projectiveZeroLocus K S := by
  refine ⟨fun hZ ↦ ?_, fun ⟨S, hS, hZ⟩ ↦ hZ ▸ isClosed_projectiveZeroLocus S hS⟩
  obtain ⟨W, hW_closed, hW_iff⟩ := isClosed_projectiveZariskiTopology_iff.mp hZ
  let S : Set (MvPolynomial (Fin (n + 1)) K) :=
    {F | (∃ d, F.IsHomogeneous d) ∧ ∀ w ∈ W, MvPolynomial.aeval w F = 0}
  refine ⟨S, fun _ hF ↦ hF.1, ?_⟩
  ext x; induction x using Projectivization.ind with | h v hv =>
  rw [MvPolynomial.mem_projectiveZeroLocus_iff]
  refine ⟨fun hxZ F ⟨⟨d, hFd⟩, hFW⟩ ↦
      (hFd.mem_projectiveZeroSet_mk_iff hv).mpr (hFW v ((hW_iff v hv).mpr hxZ)),
    fun hxS ↦ ?_⟩
  rw [← hW_iff v hv, ← (MvPolynomial.isClosed_iff_isAlgebraicSet.mp hW_closed).zariskiClosure_eq,
    MvPolynomial.zariskiClosure_apply, MvPolynomial.mem_zeroLocus_iff]
  intro P hPW
  have hcone : ∀ (w : Fin (n + 1) → K) (t : K), w ∈ W → t ≠ 0 → t • w ∈ W := by
    intro w t hw ht
    rcases eq_or_ne w 0 with rfl | hw0
    · rwa [smul_zero]
    · have hne : t • w ≠ 0 := smul_ne_zero ht hw0
      have hmk : Projectivization.mk K (t • w) hne = Projectivization.mk K w hw0 :=
        (Projectivization.mk_eq_mk_iff K (t • w) w hne hw0).mpr ⟨Units.mk0 t ht, rfl⟩
      rw [hW_iff (t • w) hne, hmk]; exact (hW_iff w hw0).mp hw
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  have hd_mem : MvPolynomial.homogeneousComponent d P ∈ S :=
    ⟨⟨d, MvPolynomial.homogeneousComponent_isHomogeneous d P⟩, fun w hw ↦
      aeval_homogeneousComponent_eq_zero_of_cone hcone
        ((MvPolynomial.mem_vanishingIdeal_iff).mp hPW) w hw d⟩
  exact ((MvPolynomial.homogeneousComponent_isHomogeneous d P).mem_projectiveZeroSet_mk_iff
    hv).mp (hxS _ hd_mem)

/-- Over any field `K`, `projectiveZariskiTopology K n` is a `T₁` space (every point is closed).
-/
theorem t1Space_projectiveZariskiTopology (K : Type*) [Field K] (n : ℕ) :
    @T1Space (Projectivization K (Fin (n + 1) → K)) (projectiveZariskiTopology K n) := by
  let : TopologicalSpace (Projectivization K (Fin (n + 1) → K)) := projectiveZariskiTopology K n
  refine ⟨fun x ↦ ?_⟩
  induction x using Projectivization.ind with | h v hv =>
  obtain ⟨i₀, hvi₀⟩ := Function.ne_iff.mp hv
  let F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K :=
    fun j ↦ MvPolynomial.C (v i₀) * MvPolynomial.X j - MvPolynomial.C (v j) * MvPolynomial.X i₀
  have hF_hom : ∀ j : Fin (n + 1), (F j).IsHomogeneous 1 := fun j ↦
    ((MvPolynomial.isHomogeneous_X K j).C_mul (v i₀)).sub
      ((MvPolynomial.isHomogeneous_X K i₀).C_mul (v j))
  suffices hset : MvPolynomial.projectiveZeroLocus K (Set.range F) =
      {Projectivization.mk K v hv} from
    hset ▸ isClosed_projectiveZeroLocus (Set.range F) (by rintro _ ⟨j, rfl⟩; exact ⟨1, hF_hom j⟩)
  ext y; induction y using Projectivization.ind with | h w hw =>
  rw [MvPolynomial.mem_projectiveZeroLocus_iff, mem_singleton_iff]
  refine ⟨fun hmem ↦ ?_, fun hmk ↦ ?_⟩
  · have hrel : ∀ j : Fin (n + 1), v i₀ * w j = v j * w i₀ := fun j ↦ by
      simpa [F, sub_eq_zero] using (hF_hom j).mem_projectiveZeroSet_mk_iff hw |>.mp
        (hmem (F j) ⟨j, rfl⟩)
    have hwi₀ : w i₀ ≠ 0 := fun h0 ↦ hw <| funext fun j ↦
      (mul_eq_zero.mp (by simpa [h0] using hrel j)).resolve_left hvi₀
    refine (Projectivization.mk_eq_mk_iff K w v hw hv).mpr
      ⟨Units.mk0 (w i₀ / v i₀) (div_ne_zero hwi₀ hvi₀), funext fun j ↦ ?_⟩
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0]
    rw [div_mul_eq_mul_div, mul_comm (w i₀) (v j), ← hrel j, mul_div_cancel_left₀ _ hvi₀]
  · obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K w v hw hv).mp hmk
    rintro _ ⟨j, rfl⟩
    rw [(hF_hom j).mem_projectiveZeroSet_mk_iff hw]
    have hj := congr_fun hu.symm j; have hi := congr_fun hu.symm i₀
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at hj hi
    simp only [F, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [hj, hi]; ring

/-- Over any algebraically closed field `K`, `(Fin n → K, MvPolynomial.zariskiTopology K (Fin n))`
is a preirreducible topological space. -/
theorem preirreducibleSpace_zariskiTopology (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ) :
    @PreirreducibleSpace (Fin n → K) (MvPolynomial.zariskiTopology K (Fin n)) := by
  let : TopologicalSpace (Fin n → K) := MvPolynomial.zariskiTopology K (Fin n)
  refine ⟨?_⟩; rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro z₁ z₂ hz₁ hz₂ huniv; by_contra hnot; rw [not_or] at hnot
  obtain ⟨I₁, rfl⟩ := MvPolynomial.isClosed_iff_isAlgebraicSet.mp hz₁
  obtain ⟨I₂, rfl⟩ := MvPolynomial.isClosed_iff_isAlgebraicSet.mp hz₂
  obtain ⟨p, hpI₁, hp0⟩ := (Submodule.ne_bot_iff I₁).mp fun h ↦ hnot.1 (by simp [h])
  obtain ⟨q, hqI₂, hq0⟩ := (Submodule.ne_bot_iff I₂).mp fun h ↦ hnot.2 (by simp [h])
  have hbot : MvPolynomial.vanishingIdeal K (Set.univ : Set (Fin n → K)) = ⊥ := by
    rw [show (Set.univ : Set (Fin n → K)) = Set.univ.pi (fun _ : Fin n ↦ Set.univ) by ext; simp]
    exact MvPolynomial.vanishingIdeal_pi_eq_bot fun _ ↦ Set.infinite_univ
  have hpq_not : p * q ∉ MvPolynomial.vanishingIdeal K (Set.univ : Set (Fin n → K)) := by
    rw [hbot, Ideal.mem_bot]; exact mul_ne_zero hp0 hq0
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hpq_not; push Not at hpq_not
  obtain ⟨x, _, hx_ne⟩ := hpq_not; rw [map_mul] at hx_ne
  rcases huniv (mem_univ x) with hx₁ | hx₂
  · exact hx_ne (by rw [MvPolynomial.mem_zeroLocus_iff.mp hx₁ p hpI₁, zero_mul])
  · exact hx_ne (by rw [MvPolynomial.mem_zeroLocus_iff.mp hx₂ q hqI₂, mul_zero])

/-- Over any algebraically closed field `K`, `(ℙ_K^n, projectiveZariskiTopology K n)` is a
preirreducible topological space. -/
theorem preirreducibleSpace_projectiveZariskiTopology (K : Type*) [Field K] [IsAlgClosed K]
    (n : ℕ) :
    @PreirreducibleSpace (Projectivization K (Fin (n + 1) → K))
      (projectiveZariskiTopology K n) := by
  let : TopologicalSpace (Fin (n + 1) → K) := MvPolynomial.zariskiTopology K (Fin (n + 1))
  let : TopologicalSpace (Projectivization K (Fin (n + 1) → K)) := projectiveZariskiTopology K n
  have : PreirreducibleSpace (Fin (n + 1) → K) := preirreducibleSpace_zariskiTopology K (n + 1)
  have : T1Space (Fin (n + 1) → K) := MvPolynomial.t1Space K (Fin (n + 1))
  let U : Set (Fin (n + 1) → K) := {v | v ≠ 0}
  have hU_open : IsOpen U :=
    (show U = ({0} : Set (Fin (n + 1) → K))ᶜ by ext; simp [U]) ▸ isClosed_singleton.isOpen_compl
  have : PreirreducibleSpace U := Subtype.preirreducibleSpace fun A B hAo hBo ⟨x, hxU, hxA⟩
      ⟨y, hyU, hyB⟩ ↦ by
    obtain ⟨z, _, hzAU, hzBU⟩ := PreirreducibleSpace.isPreirreducible_univ
      (U ∩ A) (U ∩ B) (hU_open.inter hAo) (hU_open.inter hBo)
      ⟨x, mem_univ x, hxU, hxA⟩ ⟨y, mem_univ y, hyU, hyB⟩
    exact ⟨z, hzAU.1, hzAU.2, hzBU.2⟩
  refine ⟨?_⟩; rw [← (projMk_surjective K n).range_eq, ← Set.image_univ]
  exact PreirreducibleSpace.isPreirreducible_univ.image _ (projMk_continuous K n).continuousOn

/-- Over any field `K`, `(Fin n → K, MvPolynomial.zariskiTopology K (Fin n))` is a Noetherian
topological space. -/
theorem noetherianSpace_zariskiTopology (K : Type*) [Field K] (n : ℕ) :
    @TopologicalSpace.NoetherianSpace (Fin n → K) (MvPolynomial.zariskiTopology K (Fin n)) := by
  let : TopologicalSpace (Fin n → K) := MvPolynomial.zariskiTopology K (Fin n)
  let f : TopologicalSpace.Opens (Fin n → K) → Ideal (MvPolynomial (Fin n) K) :=
    fun U ↦ MvPolynomial.vanishingIdeal K (Uᶜ : Set (Fin n → K))
  have hf_lt : ∀ {U₁ U₂ : TopologicalSpace.Opens (Fin n → K)}, U₁ < U₂ → f U₁ < f U₂ :=
    fun {U₁ U₂} hlt ↦ by
      have hss : (U₁ : Set (Fin n → K)) ⊂ U₂ := SetLike.coe_ssubset_coe.mpr hlt
      have hsub : (U₂ᶜ : Set (Fin n → K)) ⊆ U₁ᶜ := compl_subset_compl.mpr hss.subset
      have hle : MvPolynomial.vanishingIdeal K (U₁ᶜ : Set (Fin n → K)) ≤
          MvPolynomial.vanishingIdeal K (U₂ᶜ : Set (Fin n → K)) :=
        fun p hp x hx ↦ hp x (hsub hx)
      refine lt_of_le_of_ne hle fun heq ↦ hss.ne ?_
      have hZ1 :=
        (MvPolynomial.isClosed_iff_isAlgebraicSet.mp U₁.isOpen.isClosed_compl).zariskiClosure_eq
      have hZ2 :=
        (MvPolynomial.isClosed_iff_isAlgebraicSet.mp U₂.isOpen.isClosed_compl).zariskiClosure_eq
      rw [MvPolynomial.zariskiClosure_apply] at hZ1 hZ2
      exact compl_injective
        (hZ1.symm.trans ((congrArg (MvPolynomial.zeroLocus K) heq).trans hZ2))
  exact ⟨(Subrelation.wf (fun {a b} (h : GT.gt a b) ↦ (hf_lt h : GT.gt (f a) (f b)))
    (InvImage.wf f (wellFounded_gt : WellFounded (GT.gt : Ideal (MvPolynomial (Fin n) K) → _ →
      Prop)))).apply⟩

/-- Over any field `K`, `(ℙ_K^n, projectiveZariskiTopology K n)` is a Noetherian topological space.
-/
theorem noetherianSpace_projectiveZariskiTopology (K : Type*) [Field K] (n : ℕ) :
    @TopologicalSpace.NoetherianSpace (Projectivization K (Fin (n + 1) → K))
      (projectiveZariskiTopology K n) := by
  let : TopologicalSpace (Fin (n + 1) → K) := MvPolynomial.zariskiTopology K (Fin (n + 1))
  let : TopologicalSpace (Projectivization K (Fin (n + 1) → K)) := projectiveZariskiTopology K n
  have : TopologicalSpace.NoetherianSpace (Fin (n + 1) → K) :=
    noetherianSpace_zariskiTopology K (n + 1)
  have hsub : TopologicalSpace.NoetherianSpace {v : Fin (n + 1) → K | v ≠ 0} :=
    TopologicalSpace.NoetherianSpace.set {v : Fin (n + 1) → K | v ≠ 0}
  exact @TopologicalSpace.noetherianSpace_of_surjective
    {v : Fin (n + 1) → K // v ≠ 0} (Projectivization K (Fin (n + 1) → K)) _ _ hsub
    (fun v : {v : Fin (n + 1) → K // v ≠ 0} ↦ Projectivization.mk K v.1 v.2)
    (projMk_continuous K n) (projMk_surjective K n)

end ZariskiSpaces

/-! ### 2. Repaired Corollary 4.7 (`\label{cor1}`, `main.tex:780-790`) -/

section RepairedCorollary47

@[instance_reducible]
private def cocountableMeasurableSpace (K : Type*) : MeasurableSpace K where
  MeasurableSet' s := s.Countable ∨ sᶜ.Countable
  measurableSet_empty := Or.inl Set.countable_empty
  measurableSet_compl s hs := by simpa [or_comm] using hs
  measurableSet_iUnion f hf := by
    by_cases h : ∀ i, (f i).Countable
    · exact Or.inl (Set.countable_iUnion h)
    · push Not at h; obtain ⟨i₀, hi₀⟩ := h
      exact Or.inr (((hf i₀).resolve_left hi₀).mono
        (Set.compl_iUnion f ▸ Set.iInter_subset _ i₀))

private lemma cocountable_sigmaAdditive {K : Type*}
    ⦃f : ℕ → Set K⦄ (hf : ∀ i, MeasurableSet[cocountableMeasurableSpace K] (f i))
    (hdisj : Pairwise fun i j ↦ Disjoint (f i) (f j)) :
    (∑' i, @ite ℝ≥0∞ (f i).Countable (Classical.propDecidable _) 0 1) =
      @ite ℝ≥0∞ (⋃ i, f i).Countable (Classical.propDecidable _) 0 1 := by
  classical
  by_cases h : ∀ i, (f i).Countable
  · simp [h, Set.countable_iUnion h]
  · push Not at h; obtain ⟨i₀, hi₀⟩ := h
    have hi₀c : (f i₀)ᶜ.Countable := (hf i₀).resolve_left hi₀
    have huniq : ∀ i, (if (f i).Countable then (0 : ℝ≥0∞) else 1) =
        if i = i₀ then 1 else 0 := fun i ↦ by
      split_ifs with hc heq heq
      · exact absurd (heq ▸ hc) hi₀
      · rfl
      · rfl
      · exact absurd (hi₀c.mono (hdisj heq).subset_compl_right) hc
    simp_rw [huniq]
    rw [tsum_ite_eq i₀ (fun _ : ℕ ↦ (1 : ℝ≥0∞)),
      ite_eq_right fun hu ↦ hi₀ (hu.mono (Set.subset_iUnion f i₀))]

private lemma exists_not_tendstoSetwise_of_cocountable_line {K X : Type*} (hK : ¬ Countable K)
    [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
    (φ : K → X) (hφ_inj : Function.Injective φ)
    (hφ_closed : ∀ F : Set X, IsClosed F → (φ ⁻¹' F).Finite ∨ φ ⁻¹' F = Set.univ) :
    ∃ (ν : ℕ → Measure X) (μ : Measure X),
      (∀ m, IsProbabilityMeasure (ν m)) ∧ IsProbabilityMeasure μ ∧
      (∀ B : Set X, IsOpen B → Tendsto (fun m ↦ ν m B) atTop (𝓝 (μ B))) ∧
      (∀ F : Set X, IsClosed F → Tendsto (fun m ↦ ν m F) atTop (𝓝 (μ F))) ∧
      ¬ TendstoSetwise ν μ := by
  classical
  let mK : MeasurableSpace K := cocountableMeasurableSpace K
  let μ₀ : @Measure K mK := @Measure.ofMeasurable K mK
    (fun s _ ↦ @ite ℝ≥0∞ s.Countable (Classical.propDecidable _) 0 1)
    (ite_eq_left_iff.mpr fun h ↦ absurd Set.countable_empty h)
    (fun f hf hdisj ↦ (cocountable_sigmaAdditive hf hdisj).symm)
  have hprob_μ₀ : @IsProbabilityMeasure K mK μ₀ := ⟨by
    change @Measure.ofMeasurable K mK _ _ _ Set.univ = 1
    rw [@Measure.ofMeasurable_apply K mK _ _ _ Set.univ MeasurableSet.univ]
    exact ite_eq_right fun h ↦ hK (Set.countable_univ_iff.mp h)⟩
  have hφ_meas : @Measurable K X mK _ φ := by
    rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]
    refine measurable_generateFrom fun F hF ↦ ?_
    rcases hφ_closed F hF with hfin | huniv
    · exact Or.inl hfin.countable
    · exact Or.inr (by rw [huniv, compl_univ]; exact Set.countable_empty)
  let μ : Measure X := @Measure.map K X mK _ φ μ₀
  have hprob_μ : IsProbabilityMeasure μ := ⟨by
    change (@Measure.map K X mK _ φ μ₀) Set.univ = 1
    rw [@Measure.map_apply K X mK _ μ₀ φ hφ_meas Set.univ MeasurableSet.univ, Set.preimage_univ]
    exact @measure_univ K mK μ₀ hprob_μ₀⟩
  have hinf_K : Infinite K := by
    by_contra hnot; rw [not_infinite_iff_finite] at hnot; exact hK inferInstance
  let c : ℕ ↪ K := Infinite.natEmbedding K
  let ν : ℕ → Measure X := fun m ↦ Measure.dirac (φ (c m))
  have hμ_zero : ∀ S : Set X, MeasurableSet S → (φ ⁻¹' S).Countable → μ S = 0 := fun S hS hcnt ↦ by
    change (@Measure.map K X mK _ φ μ₀) S = 0
    rw [@Measure.map_apply K X mK _ μ₀ φ hφ_meas S hS]
    change @Measure.ofMeasurable K mK _ _ _ (φ ⁻¹' S) = 0
    rw [@Measure.ofMeasurable_apply K mK _ _ _ (φ ⁻¹' S) (Or.inl hcnt)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hcnt h
  have hclosed_lim : ∀ F : Set X, IsClosed F → Tendsto (fun m ↦ ν m F) atTop (𝓝 (μ F)) := by
    intro F hF
    rcases hφ_closed F hF with hfin | huniv
    · obtain ⟨N, hN⟩ := (hfin.preimage c.injective.injOn).bddAbove
      refine tendsto_atTop_of_eventually_const (i₀ := N + 1) fun m hm ↦ ?_
      have hm_not : φ (c m) ∉ F := fun hmem ↦ by have := hN hmem; omega
      simp [ν, hμ_zero F hF.measurableSet hfin.countable, Measure.dirac_apply' _ hF.measurableSet,
        hm_not]
    · have hμF : μ F = 1 := by
        change (@Measure.map K X mK _ φ μ₀) F = 1
        rw [@Measure.map_apply K X mK _ μ₀ φ hφ_meas F hF.measurableSet, huniv]
        exact @measure_univ K mK μ₀ hprob_μ₀
      have hνF : ∀ m, ν m F = 1 := fun m ↦
        Measure.dirac_apply_of_mem (by rw [← mem_preimage, huniv]; exact mem_univ _)
      simp_rw [hνF, hμF]; exact tendsto_const_nhds
  have hopen_lim : ∀ B : Set X, IsOpen B → Tendsto (fun m ↦ ν m B) atTop (𝓝 (μ B)) := by
    intro B hB
    have hcl := (tendsto_measure_iff_tendsto_measureReal Bᶜ).mp (hclosed_lim Bᶜ hB.isClosed_compl)
    refine (tendsto_measure_iff_tendsto_measureReal B).mpr ?_
    have hreal : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], ρ.real B = 1 - ρ.real Bᶜ :=
      fun ρ _ ↦ by
        have hadd := measureReal_add_measureReal_compl (μ := ρ) hB.measurableSet
        rw [probReal_univ] at hadd; linarith
    simp_rw [hreal]; exact tendsto_const_nhds.sub hcl
  have hnot_set : ¬ TendstoSetwise ν μ := by
    intro hset
    let A : Set X := φ '' Set.range c
    have hA_meas : MeasurableSet A :=
      (show A = ⋃ m : ℕ, {φ (c m)} by ext x; simp [A, eq_comm]) ▸
        MeasurableSet.iUnion fun _ ↦ isClosed_singleton.measurableSet
    have hlimA := tendstoSetwise_iff_forall_measurableSet_ennreal.mp hset A hA_meas
    have hνA : ∀ m : ℕ, ν m A = 1 := fun m ↦ Measure.dirac_apply_of_mem ⟨c m, ⟨m, rfl⟩, rfl⟩
    rw [hμ_zero A hA_meas ((hφ_inj.preimage_image (Set.range c)) ▸ Set.countable_range c)]
      at hlimA
    exact one_ne_zero (tendsto_nhds_unique (by simp_rw [hνA]; exact tendsto_const_nhds) hlimA)
  exact ⟨ν, μ, fun _ ↦ inferInstance, hprob_μ, hopen_lim, hclosed_lim, hnot_set⟩

private lemma poly_line_preimage_finite_or_univ {K : Type*} [Field K] {m : ℕ}
    (v : K → Fin m → K) (hv_poly : ∀ i : Fin m, ∃ q : Polynomial K, ∀ t : K, v t i = q.eval t)
    {W : Set (Fin m → K)} (hW : MvPolynomial.IsAlgebraicSet K W) :
    (v ⁻¹' W).Finite ∨ v ⁻¹' W = Set.univ := by
  classical
  choose q hq using hv_poly; obtain ⟨I, rfl⟩ := hW
  let Q : MvPolynomial (Fin m) K →ₐ[K] Polynomial K := MvPolynomial.aeval q
  have hQ_eval : ∀ (p : MvPolynomial (Fin m) K) (t : K),
      (Q p).eval t = MvPolynomial.eval (v t) p := fun p t ↦ by
    have hcomp : (Polynomial.aeval t).comp Q = MvPolynomial.aeval (v t) := by
      ext i; simp [Q, hq i t]
    simpa [Polynomial.coe_aeval_eq_eval, MvPolynomial.aeval_eq_eval] using AlgHom.congr_fun hcomp p
  by_cases hex : ∃ p ∈ I, Q p ≠ 0
  · obtain ⟨p, hpI, hp0⟩ := hex
    refine Or.inl ((Polynomial.finite_setOfPred_isRoot hp0).subset fun t ht ↦ ?_)
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hQ_eval p t]
    simpa [MvPolynomial.aeval_eq_eval] using MvPolynomial.mem_zeroLocus_iff.mp ht p hpI
  · push Not at hex
    refine Or.inr (Set.eq_univ_of_forall fun t ↦ MvPolynomial.mem_zeroLocus_iff.mpr fun p hpI ↦ ?_)
    have h0 := congrArg (fun f : Polynomial K ↦ f.eval t) (hex p hpI)
    rw [Polynomial.eval_zero, hQ_eval p t] at h0; simpa [MvPolynomial.aeval_eq_eval] using h0

/-- **Repaired Corollary 4.7 (`\label{cor1}`, `main.tex:780-790`) — Affine case**:
Over any uncountable field `K` (in particular, any uncountable algebraically closed field) and
`2 ≤ n`, the affine space `Fin n → K` with `MvPolynomial.zariskiTopology K (Fin n)` admits Borel
probability measures `ν_m` and `μ` converging on every Zariski open set and every Zariski closed
set while `¬ TendstoSetwise ν μ`. -/
theorem zariski_affine_not_tendstoSetwise_of_uncountable
    (K : Type*) [Field K] (hK : ¬ Countable K) (n : ℕ) (hn : 2 ≤ n) :
    let : TopologicalSpace (Fin n → K) := MvPolynomial.zariskiTopology K (Fin n)
    let : MeasurableSpace (Fin n → K) := borel (Fin n → K)
    ∃ (ν : ℕ → Measure (Fin n → K)) (μ : Measure (Fin n → K)),
      (∀ m, IsProbabilityMeasure (ν m)) ∧ IsProbabilityMeasure μ ∧
      (∀ B : Set (Fin n → K), IsOpen B → Tendsto (fun m ↦ ν m B) atTop (𝓝 (μ B))) ∧
      (∀ F : Set (Fin n → K), IsClosed F → Tendsto (fun m ↦ ν m F) atTop (𝓝 (μ F))) ∧
      ¬ TendstoSetwise ν μ := by
  let : TopologicalSpace (Fin n → K) := MvPolynomial.zariskiTopology K (Fin n)
  let : MeasurableSpace (Fin n → K) := borel (Fin n → K)
  have : BorelSpace (Fin n → K) := ⟨rfl⟩
  have : T1Space (Fin n → K) := MvPolynomial.t1Space K (Fin n)
  let idx₁ : Fin n := ⟨1, by omega⟩
  let φ : K → Fin n → K := fun t ↦ Pi.single idx₁ t
  have hφ_poly : ∀ i : Fin n, ∃ q : Polynomial K, ∀ t : K, φ t i = q.eval t := fun i ↦ by
    by_cases hi : i = idx₁
    · subst hi; exact ⟨Polynomial.X, fun t ↦ by simp [φ]⟩
    · exact ⟨0, fun t ↦ by simp [φ, Pi.single_eq_of_ne hi]⟩
  exact exists_not_tendstoSetwise_of_cocountable_line hK φ
    (fun t₁ t₂ h ↦ by simpa [φ] using congr_fun h idx₁) fun F hF ↦
      poly_line_preimage_finite_or_univ φ hφ_poly (MvPolynomial.isClosed_iff_isAlgebraicSet.mp hF)

/-- **Repaired Corollary 4.7 (`\label{cor1}`, `main.tex:780-790`) — Projective case**:
Over any uncountable field `K` (in particular, any uncountable algebraically closed field) and
`2 ≤ n`, the projective space `ℙ_K^n = Projectivization K (Fin (n + 1) → K)` with
`projectiveZariskiTopology K n` admits Borel probability measures `ν_m` and `μ` converging on every
Zariski open set and every Zariski closed set while `¬ TendstoSetwise ν μ`. -/
theorem zariski_projective_not_tendstoSetwise_of_uncountable
    (K : Type*) [Field K] (hK : ¬ Countable K) (n : ℕ) (hn : 2 ≤ n) :
    let P := Projectivization K (Fin (n + 1) → K)
    let : TopologicalSpace P := projectiveZariskiTopology K n
    let : MeasurableSpace P := borel P
    ∃ (ν : ℕ → Measure P) (μ : Measure P),
      (∀ m, IsProbabilityMeasure (ν m)) ∧ IsProbabilityMeasure μ ∧
      (∀ B : Set P, IsOpen B → Tendsto (fun m ↦ ν m B) atTop (𝓝 (μ B))) ∧
      (∀ F : Set P, IsClosed F → Tendsto (fun m ↦ ν m F) atTop (𝓝 (μ F))) ∧
      ¬ TendstoSetwise ν μ := by
  let P := Projectivization K (Fin (n + 1) → K)
  let : TopologicalSpace P := projectiveZariskiTopology K n
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  have : T1Space P := t1Space_projectiveZariskiTopology K n
  let idx₀ : Fin (n + 1) := ⟨0, by omega⟩; let idx₁ : Fin (n + 1) := ⟨1, by omega⟩
  have h01 : idx₀ ≠ idx₁ := by simp [idx₀, idx₁, Fin.ext_iff]
  let v : K → Fin (n + 1) → K := fun t ↦ Pi.single idx₀ 1 + Pi.single idx₁ t
  have hv_ne : ∀ t : K, v t ≠ 0 := fun t h0 ↦ by
    have hval := congr_fun h0 idx₀; simp [v, idx₀, idx₁, Pi.single_eq_same] at hval
  let ψ : K → P := fun t ↦ Projectivization.mk K (v t) (hv_ne t)
  have hψ_inj : Function.Injective ψ := fun t₁ t₂ h ↦ by
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K (v t₁) (v t₂) (hv_ne t₁) (hv_ne t₂)).mp h
    have h0 := congr_fun hu idx₀; have h1 := congr_fun hu idx₁
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, v, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h01.symm, add_zero, zero_add, mul_one] at h0 h1
    rw [h0, one_mul] at h1; exact h1.symm
  have hv_poly : ∀ i : Fin (n + 1), ∃ q : Polynomial K, ∀ t : K, v t i = q.eval t := fun i ↦ by
    by_cases hi0 : i = idx₀
    · subst hi0; exact ⟨1, fun t ↦ by simp [v, Pi.single_eq_of_ne h01]⟩
    · by_cases hi1 : i = idx₁
      · subst hi1; exact ⟨Polynomial.X, fun t ↦ by simp [v, Pi.single_eq_of_ne hi0]⟩
      · exact ⟨0, fun t ↦ by simp [v, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1]⟩
  refine exists_not_tendstoSetwise_of_cocountable_line hK ψ hψ_inj fun F hF ↦ ?_
  obtain ⟨W, hW_closed, hW_iff⟩ := isClosed_projectiveZariskiTopology_iff.mp hF
  rw [show ψ ⁻¹' F = v ⁻¹' W by ext t; exact (hW_iff (v t) (hv_ne t)).symm]
  exact poly_line_preimage_finite_or_univ v hv_poly
    (MvPolynomial.isClosed_iff_isAlgebraicSet.mp hW_closed)

/-- Non-vacuity witness for repaired Corollary 4.7 (`\label{cor1}`) on `𝔸²_ℂ = Fin 2 → ℂ`. -/
theorem zariski_affine_complex_witness :
    let : TopologicalSpace (Fin 2 → ℂ) := MvPolynomial.zariskiTopology ℂ (Fin 2)
    let : MeasurableSpace (Fin 2 → ℂ) := borel (Fin 2 → ℂ)
    ∃ (ν : ℕ → Measure (Fin 2 → ℂ)) (μ : Measure (Fin 2 → ℂ)),
      (∀ m, IsProbabilityMeasure (ν m)) ∧ IsProbabilityMeasure μ ∧
      (∀ B : Set (Fin 2 → ℂ), IsOpen B → Tendsto (fun m ↦ ν m B) atTop (𝓝 (μ B))) ∧
      (∀ F : Set (Fin 2 → ℂ), IsClosed F → Tendsto (fun m ↦ ν m F) atTop (𝓝 (μ F))) ∧
      ¬ TendstoSetwise ν μ := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact zariski_affine_not_tendstoSetwise_of_uncountable ℂ not_countable 2 le_rfl

/-- Non-vacuity witness for repaired Corollary 4.7 (`\label{cor1}`) on
`ℙ²_ℂ = Projectivization ℂ (Fin 3 → ℂ)`. -/
theorem zariski_projective_complex_witness :
    let P := Projectivization ℂ (Fin 3 → ℂ)
    let : TopologicalSpace P := projectiveZariskiTopology ℂ 2
    let : MeasurableSpace P := borel P
    ∃ (ν : ℕ → Measure P) (μ : Measure P),
      (∀ m, IsProbabilityMeasure (ν m)) ∧ IsProbabilityMeasure μ ∧
      (∀ B : Set P, IsOpen B → Tendsto (fun m ↦ ν m B) atTop (𝓝 (μ B))) ∧
      (∀ F : Set P, IsClosed F → Tendsto (fun m ↦ ν m F) atTop (𝓝 (μ F))) ∧
      ¬ TendstoSetwise ν μ := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact zariski_projective_not_tendstoSetwise_of_uncountable ℂ not_countable 2 le_rfl

private lemma countable_t1_tsum_inter {P : Type*} [TopologicalSpace P] [T1Space P] [Countable P]
    [MeasurableSpace P] [BorelSpace P] (ρ : Measure P) [IsProbabilityMeasure ρ] (S : Set P) :
    Summable (fun x : P ↦ ρ.real ({x} ∩ S)) ∧ ρ.real S = ∑' x : P, ρ.real ({x} ∩ S) := by
  have hmeas_P : ∀ T : Set P, MeasurableSet T := fun T ↦
    biUnion_of_singleton T ▸ MeasurableSet.biUnion (to_countable T)
      fun x _ ↦ isClosed_singleton.measurableSet
  have h_enn : ρ S = ∑' x : P, ρ ({x} ∩ S) := by
    conv_lhs => rw [show S = ⋃ x : P, ({x} ∩ S : Set P) by ext y; simp]
    exact measure_iUnion
      (fun _ _ h ↦ Disjoint.mono inter_subset_left inter_subset_left (disjoint_singleton.mpr h))
      (fun x ↦ (hmeas_P {x}).inter (hmeas_P S))
  have h1 := ENNReal.tsum_toReal_eq (fun x : P ↦ measure_ne_top ρ ({x} ∩ S))
  simp_rw [← measureReal_def] at h1
  rw [← h_enn] at h1; refine ⟨?_, h1⟩
  by_contra hnot; rw [tsum_eq_zero_of_not_summable hnot] at h1
  have h0 : ρ S = 0 := by
    simpa [ofReal_measureReal (measure_ne_top ρ S)] using congrArg ENNReal.ofReal h1
  apply hnot
  have hzx : ∀ x : P, ρ.real ({x} ∩ S) = 0 := fun x ↦ by
    rw [measureReal_def, le_antisymm ((measure_mono inter_subset_right).trans_eq h0) bot_le,
      ENNReal.toReal_zero]
  simp_rw [hzx]; exact summable_zero

private lemma countable_t1_prob_tsum {P : Type*} [TopologicalSpace P] [T1Space P] [Countable P]
    [MeasurableSpace P] [BorelSpace P] (ρ : Measure P) [IsProbabilityMeasure ρ] :
    Summable (fun x : P ↦ ρ.real {x}) ∧ ∑' x : P, ρ.real {x} = 1 := by
  have h := countable_t1_tsum_inter ρ univ
  simp only [inter_univ, probReal_univ] at h
  exact ⟨h.1, h.2.symm⟩

private lemma countable_t1_tvDist_le {P : Type*} [TopologicalSpace P] [T1Space P] [Countable P]
    [MeasurableSpace P] [BorelSpace P] (ν μ : Measure P)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hsum_ν : Summable (fun x : P ↦ ν.real {x}))
    (hsum_μ : Summable (fun x : P ↦ μ.real {x})) :
    MeasureTheory.tvDist ν μ ≤ 2 * ∑' x : P, |ν.real {x} - μ.real {x}| := by
  refine (tvDist_le_two_mul_sSup_measurableSet ν μ).trans
    (mul_le_mul_of_nonneg_left (csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ ?_) zero_le_two)
  rintro _ ⟨A, _, rfl⟩
  have hAν := countable_t1_tsum_inter ν A
  have hAμ := countable_t1_tsum_inter μ A
  rw [hAν.2, hAμ.2, ← hAν.1.tsum_sub hAμ.1]
  have hterm_le : ∀ x : P, ‖ν.real ({x} ∩ A) - μ.real ({x} ∩ A)‖ ≤ |ν.real {x} - μ.real {x}| :=
    fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
  have hdiff_sum : Summable (fun x : P ↦ |ν.real {x} - μ.real {x}|) := (hsum_ν.sub hsum_μ).abs
  have hnorm_sum : Summable (fun x : P ↦ ‖ν.real ({x} ∩ A) - μ.real ({x} ∩ A)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdiff_sum
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    (Summable.tsum_le_tsum hterm_le hnorm_sum hdiff_sum)

private lemma scheffe_prob_tsum_eq {P : Type*} (u v : P → ℝ)
    (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ x, 0 ≤ v x)
    (hu_sum : Summable u) (hv_sum : Summable v)
    (hu_tot : ∑' x, u x = 1) (hv_tot : ∑' x, v x = 1) :
    (∑' x : P, |u x - v x|) = 2 * ∑' x : P, max (v x - u x) 0 := by
  have hid : ∀ x : P, |u x - v x| = (u x - v x) + 2 * max (v x - u x) 0 := fun x ↦ by
    rcases le_total (u x) (v x) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
  have hh_summ : Summable (fun x : P ↦ 2 * max (v x - u x) 0) :=
    Summable.mul_left 2 (Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun x ↦ max_le (sub_le_self _ (hu_nn x)) (hv_nn x)) hv_sum)
  simp_rw [hid]
  rw [Summable.tsum_add (hu_sum.sub hv_sum) hh_summ,
    Summable.tsum_sub hu_sum hv_sum, hu_tot, hv_tot, sub_self, zero_add, tsum_mul_left]

private lemma tendstoTV_of_countable_t1 {P : Type*} [TopologicalSpace P] [T1Space P] [Countable P]
    [MeasurableSpace P] [BorelSpace P] (ν : ℕ → Measure P) (μ : Measure P)
    (hprob_ν : ∀ m, IsProbabilityMeasure (ν m)) (hprob_μ : IsProbabilityMeasure μ)
    (hclosed : TendstoSetFamily {F : Set P | IsClosed F} ν μ) :
    TendstoTV ν μ := by
  have hprob_tsum : ∀ (ρ : Measure P) [IsProbabilityMeasure ρ],
      Summable (fun x : P ↦ ρ.real {x}) ∧ ∑' x : P, ρ.real {x} = 1 :=
    fun ρ _ ↦ countable_t1_prob_tsum ρ
  have hsing_real : ∀ x : P, Tendsto (fun m ↦ (ν m).real {x}) atTop (𝓝 (μ.real {x})) := fun x ↦
    (tendsto_measure_iff_tendsto_measureReal {x}).mp (hclosed {x} isClosed_singleton)
  let h : ℕ → P → ℝ := fun m x ↦ max (μ.real {x} - (ν m).real {x}) 0
  have hh_bound : ∀ m x, ‖h m x‖ ≤ μ.real {x} := fun m x ↦ by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ measureReal_nonneg) measureReal_nonneg
  have hpt_x : ∀ x : P, Tendsto (fun m ↦ h m x) atTop (𝓝 0) := fun x ↦ by
    have hlim : Tendsto (fun m ↦ max (μ.real {x} - (ν m).real {x}) 0) atTop
        (𝓝 (max (μ.real {x} - μ.real {x}) 0)) :=
      (tendsto_const_nhds.sub (hsing_real x)).max tendsto_const_nhds
    rw [sub_self, max_self] at hlim
    exact hlim
  have hh_sum_tend : Tendsto (fun m ↦ ∑' x, h m x) atTop (𝓝 0) :=
    (le_antisymm (Real.tsum_le_of_sum_le (fun _ ↦ le_rfl) (fun _ ↦ by simp))
      (tsum_nonneg fun _ ↦ le_rfl) : ∑' _ : P, (0 : ℝ) = 0) ▸
      tendsto_tsum_of_dominated_convergence (hprob_tsum μ).1 hpt_x (Eventually.of_forall hh_bound)
  have hsum_eq : ∀ m, (∑' x : P, |(ν m).real {x} - μ.real {x}|) = 2 * ∑' x : P, h m x := fun m ↦
    scheffe_prob_tsum_eq (fun x ↦ (ν m).real {x}) (fun x ↦ μ.real {x})
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
      (hprob_tsum (ν m)).1 (hprob_tsum μ).1 (hprob_tsum (ν m)).2 (hprob_tsum μ).2
  rw [tendstoTV_iff_tendsto_tvDist, tendsto_iff_norm_sub_tendsto_zero]
  have hlim4 : Tendsto (fun m ↦ 4 * ∑' x : P, h m x) atTop (𝓝 (4 * 0)) :=
    hh_sum_tend.const_mul 4
  rw [mul_zero] at hlim4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by
      have h4 : (fun m ↦ 2 * ∑' x : P, |(ν m).real {x} - μ.real {x}|) =
          fun m ↦ 4 * ∑' x : P, h m x := funext fun m ↦ by rw [hsum_eq m]; ring
      simpa only [← h4] using hlim4)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun m ↦ ?_)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg MeasureTheory.tvDist_nonneg]
  exact countable_t1_tvDist_le (ν m) μ (hprob_tsum (ν m)).1 (hprob_tsum μ).1

/-- Projective counterexample over countable algebraically closed fields: for
`K = AlgebraicClosure (ZMod 2)`, every singleton in `ℙ²_K = Projectivization K (Fin 3 → K)` is
Zariski closed, so convergence of Borel probability measures on all Zariski closed sets implies
total variation convergence (complementing `erratum_zariski_countable_algClosed_counterexample`). -/
theorem erratum_zariski_projective_countable_algClosed_counterexample :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Countable K),
      let P := Projectivization K (Fin 3 → K)
      let : TopologicalSpace P := projectiveZariskiTopology K 2
      let : MeasurableSpace P := borel P
      (∀ x : P, IsClosed ({x} : Set P)) ∧
      (∀ (ν : ℕ → Measure P) (μ : Measure P),
        (∀ m, IsProbabilityMeasure (ν m)) → IsProbabilityMeasure μ →
        TendstoSetFamily {F : Set P | IsClosed F} ν μ →
        TendstoTV ν μ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK_cnt : Countable (AlgebraicClosure (ZMod 2)) := by
    rw [← Set.countable_univ_iff, show (Set.univ : Set (AlgebraicClosure (ZMod 2))) =
      {x : AlgebraicClosure (ZMod 2) | IsAlgebraic (ZMod 2) x} by
        ext x; simp [Algebra.IsAlgebraic.isAlgebraic]]
    exact Algebraic.countable (ZMod 2) (AlgebraicClosure (ZMod 2))
  refine ⟨AlgebraicClosure (ZMod 2), inferInstance, inferInstance, hK_cnt,
    fun x ↦ (t1Space_projectiveZariskiTopology (AlgebraicClosure (ZMod 2)) 2).t1 x,
    fun ν μ hprob_ν hprob_μ hclosed ↦ ?_⟩
  let K := AlgebraicClosure (ZMod 2); let P := Projectivization K (Fin 3 → K)
  let : TopologicalSpace P := projectiveZariskiTopology K 2
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  have : T1Space P := t1Space_projectiveZariskiTopology K 2
  have : Countable P := Quotient.countable
  exact tendstoTV_of_countable_t1 ν μ hprob_ν hprob_μ hclosed

end RepairedCorollary47

/-! ### 3. Formal Disproofs of Proposition 4.8 (`\label{pro1}`, `main.tex:803-813`) -/

section DisproofProp48

private lemma tendstoWeak_of_preirreducibleSpace (X : Type*) [TopologicalSpace X]
    [PreirreducibleSpace X] [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : ℕ → Measure X) (μ : Measure X)
    (hprob_ν : ∀ m, IsProbabilityMeasure (ν m)) (hprob_μ : IsProbabilityMeasure μ) :
    TendstoWeak ν μ := by
  rw [tendstoWeak_iff_tendsto_integral]
  intro f hf; obtain ⟨x₀⟩ := ‹Nonempty X›
  have hconst : ∀ x : X, f x = f x₀ := fun x ↦ by
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hxU, hx₀V, hUV⟩ := t2_separation hne
    obtain ⟨z, _, hzU, hzV⟩ := PreirreducibleSpace.isPreirreducible_univ
      (f ⁻¹' U) (f ⁻¹' V) (hUo.preimage hf.1) (hVo.preimage hf.1)
      ⟨x, mem_univ x, hxU⟩ ⟨x₀, mem_univ x₀, hx₀V⟩
    exact Set.disjoint_left.mp hUV hzU hzV
  have hf_eq : f = fun _ ↦ f x₀ := funext hconst
  rw [hf_eq]
  simp [integral_const, probReal_univ]

/-- **Formal Disproof of Proposition 4.8 (`\label{pro1}`, `main.tex:803-813`) — Affine case**:
Over EVERY algebraically closed field `K`, `(Fin n → K, MvPolynomial.zariskiTopology K (Fin n))`
is preirreducible, so every continuous function `f : (Fin n → K) → ℝ` is constant and EVERY
sequence of Borel probability measures `ν` converges weakly to EVERY Borel probability measure `μ`.
-/
theorem prop48_zariski_affine_tendstoWeak_always
    (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ) (hn : 2 ≤ n)
    (S : Set (MvPolynomial (Fin n) K))
    (hS : {x : Fin n → K | ∀ p ∈ S, MvPolynomial.eval x p = 0}.Infinite) :
    let : TopologicalSpace (Fin n → K) := MvPolynomial.zariskiTopology K (Fin n)
    let : MeasurableSpace (Fin n → K) := borel (Fin n → K)
    ∀ (ν : ℕ → Measure (Fin n → K)) (μ : Measure (Fin n → K)),
      (∀ m, IsProbabilityMeasure (ν m)) → IsProbabilityMeasure μ →
      TendstoWeak ν μ := by
  let _ := hn
  let : TopologicalSpace (Fin n → K) := MvPolynomial.zariskiTopology K (Fin n)
  let : MeasurableSpace (Fin n → K) := borel (Fin n → K)
  have : BorelSpace (Fin n → K) := ⟨rfl⟩
  have : PreirreducibleSpace (Fin n → K) := preirreducibleSpace_zariskiTopology K n
  have : Nonempty (Fin n → K) := ⟨hS.nonempty.some⟩
  intro _ _ ν μ hprob_ν hprob_μ
  exact tendstoWeak_of_preirreducibleSpace (Fin n → K) ν μ hprob_ν hprob_μ

/-- **Formal Disproof of Proposition 4.8 (`\label{pro1}`, `main.tex:803-813`) — Projective case**:
Over EVERY algebraically closed field `K`, `(ℙ_K^n, projectiveZariskiTopology K n)` is
preirreducible, so every continuous real-valued function is constant and EVERY sequence of Borel
probability measures `ν` converges weakly to EVERY Borel probability measure `μ`. -/
theorem prop48_zariski_projective_tendstoWeak_always
    (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ) (hn : 2 ≤ n)
    (S : Set (MvPolynomial (Fin (n + 1)) K))
    (hShom : ∀ F ∈ S, ∃ d, F.IsHomogeneous d)
    (hS : (MvPolynomial.projectiveZeroLocus K S).Infinite) :
    let P := Projectivization K (Fin (n + 1) → K)
    let : TopologicalSpace P := projectiveZariskiTopology K n
    let : MeasurableSpace P := borel P
    ∀ (ν : ℕ → Measure P) (μ : Measure P),
      (∀ m, IsProbabilityMeasure (ν m)) → IsProbabilityMeasure μ →
      TendstoWeak ν μ := by
  let _ := hn; let _ := hShom
  let P := Projectivization K (Fin (n + 1) → K)
  let : TopologicalSpace P := projectiveZariskiTopology K n
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  have : PreirreducibleSpace P := preirreducibleSpace_projectiveZariskiTopology K n
  have : Nonempty P := ⟨hS.nonempty.some⟩
  intro _ _ _ ν μ hprob_ν hprob_μ
  exact tendstoWeak_of_preirreducibleSpace P ν μ hprob_ν hprob_μ

/-- Non-vacuity witness for the standing hypotheses of Proposition 4.8 (`\label{pro1}`), exhibited
by `K = ℂ`, `n = 2`, and `S = {MvPolynomial.X 0}` in both affine and projective coordinates. -/
theorem prop48_hypotheses_nonempty :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (n : ℕ)
      (S : Set (MvPolynomial (Fin n) K))
      (Sproj : Set (MvPolynomial (Fin (n + 1)) K)),
      2 ≤ n ∧
      {x : Fin n → K | ∀ p ∈ S, MvPolynomial.eval x p = 0}.Infinite ∧
      (∀ F ∈ Sproj, ∃ d, F.IsHomogeneous d) ∧
      (MvPolynomial.projectiveZeroLocus K Sproj).Infinite := by
  refine ⟨ℂ, inferInstance, inferInstance, 2,
    {MvPolynomial.X (0 : Fin 2)}, {MvPolynomial.X (0 : Fin 3)}, le_rfl, ?_, ?_, ?_⟩
  · exact Set.infinite_of_injective_forall_mem (f := fun t : ℂ ↦ (![0, t] : Fin 2 → ℂ))
      (fun t₁ t₂ h ↦ by simpa using congr_fun h 1) fun t ↦ by simp
  · rintro F rfl; exact ⟨1, MvPolynomial.isHomogeneous_X ℂ 0⟩
  · let v : ℂ → Fin 3 → ℂ := fun t ↦ ![0, 1, t]
    have hv : ∀ t : ℂ, v t ≠ 0 := fun t h0 ↦ by have h1 := congr_fun h0 1; simp [v] at h1
    refine Set.infinite_of_injective_forall_mem
      (f := fun t : ℂ ↦ Projectivization.mk ℂ (v t) (hv t)) (fun t₁ t₂ h ↦ ?_) fun t ↦ ?_
    · obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ (v t₁) (v t₂) (hv t₁) (hv t₂)).mp h
      have h1 := congr_fun hu 1; have h2 := congr_fun hu 2
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, v] at h1 h2
      have hu1 : u = 1 := by simpa using h1
      have hu2 : (u : ℂ) * t₂ = t₁ := by simpa using h2
      rw [hu1, Units.val_one, one_mul] at hu2; exact hu2.symm
    · rw [MvPolynomial.projectiveZeroLocus_singleton,
        (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).mem_projectiveZeroSet_mk_iff (hv t)]
      simp [v]

end DisproofProp48

/-! ### 4. Formal Disproofs of Proposition 5.8 (`main.tex:1113-1123`) -/

section DisproofProp58

private lemma not_metrizableSpace_of_preirreducible_nontrivial {X : Type*} [TopologicalSpace X]
    [PreirreducibleSpace X] [Nontrivial X] :
    ¬ TopologicalSpace.MetrizableSpace X := by
  intro hm
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hxy
  obtain ⟨z, _, hzU, hzV⟩ := PreirreducibleSpace.isPreirreducible_univ U V hUo hVo
    ⟨x, mem_univ x, hxU⟩ ⟨y, mem_univ y, hyV⟩
  exact Set.disjoint_left.mp hUV hzU hzV

/-- **Formal Disproof of Proposition 5.8 (`main.tex:1113-1123`) — Affine case**:
Over EVERY algebraically closed field `K` and `2 ≤ n`,
`(Fin n → K, MvPolynomial.zariskiTopology K (Fin n))` is non-metrizable yet Noetherian, so uniform
convergence of Borel probability measures on all Zariski closed sets implies total variation
convergence (`TendstoTV ν μ`). -/
theorem prop58_zariski_affine_tendstoTV_of_uniform_closed
    (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ) (hn : 2 ≤ n)
    (S : Set (MvPolynomial (Fin n) K)) :
    let : TopologicalSpace (Fin n → K) := MvPolynomial.zariskiTopology K (Fin n)
    let : MeasurableSpace (Fin n → K) := borel (Fin n → K)
    ¬ TopologicalSpace.MetrizableSpace (Fin n → K) ∧
    ∀ (ν : ℕ → Measure (Fin n → K)) (μ : Measure (Fin n → K)),
      (∀ m, IsProbabilityMeasure (ν m)) → IsProbabilityMeasure μ →
      Tendsto (fun m ↦ sSup {r : ℝ | ∃ F : Set (Fin n → K),
        IsClosed F ∧ r = |(ν m).real F - μ.real F|}) atTop (𝓝 0) →
      TendstoTV ν μ := by
  let _ := S
  let : TopologicalSpace (Fin n → K) := MvPolynomial.zariskiTopology K (Fin n)
  let : MeasurableSpace (Fin n → K) := borel (Fin n → K)
  have : BorelSpace (Fin n → K) := ⟨rfl⟩
  have : PreirreducibleSpace (Fin n → K) := preirreducibleSpace_zariskiTopology K n
  have : TopologicalSpace.NoetherianSpace (Fin n → K) := noetherianSpace_zariskiTopology K n
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨not_metrizableSpace_of_preirreducible_nontrivial, fun ν μ _ _ hclosed ↦ ?_⟩
  rw [tendstoTV_iff_tendsto_tvDist]
  exact TopologicalSpace.NoetherianSpace.tendsto_tvDist_of_tendsto_sSup_isClosed hclosed

/-- **Formal Disproof of Proposition 5.8 (`main.tex:1113-1123`) — Projective case**:
Over EVERY algebraically closed field `K` and `2 ≤ n`, `(ℙ_K^n, projectiveZariskiTopology K n)`
is non-metrizable yet Noetherian, so uniform convergence of Borel probability measures on all
Zariski closed sets implies total variation convergence (`TendstoTV ν μ`). -/
theorem prop58_zariski_projective_tendstoTV_of_uniform_closed
    (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ) (hn : 2 ≤ n)
    (S : Set (MvPolynomial (Fin (n + 1)) K)) :
    let P := Projectivization K (Fin (n + 1) → K)
    let : TopologicalSpace P := projectiveZariskiTopology K n
    let : MeasurableSpace P := borel P
    ¬ TopologicalSpace.MetrizableSpace P ∧
    ∀ (ν : ℕ → Measure P) (μ : Measure P),
      (∀ m, IsProbabilityMeasure (ν m)) → IsProbabilityMeasure μ →
      Tendsto (fun m ↦ sSup {r : ℝ | ∃ F : Set P,
        IsClosed F ∧ r = |(ν m).real F - μ.real F|}) atTop (𝓝 0) →
      TendstoTV ν μ := by
  let _ := S
  let P := Projectivization K (Fin (n + 1) → K)
  let : TopologicalSpace P := projectiveZariskiTopology K n
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  have : PreirreducibleSpace P := preirreducibleSpace_projectiveZariskiTopology K n
  have : TopologicalSpace.NoetherianSpace P := noetherianSpace_projectiveZariskiTopology K n
  let idx₀ : Fin (n + 1) := ⟨0, by omega⟩; let idx₁ : Fin (n + 1) := ⟨1, by omega⟩
  have h01 : idx₀ ≠ idx₁ := by simp [idx₀, idx₁, Fin.ext_iff]
  have hv₀ : (Pi.single idx₀ (1 : K) : Fin (n + 1) → K) ≠ 0 := fun h ↦ by
    have hval := congr_fun h idx₀; simp [Pi.single_eq_same] at hval
  have hv₁ : (Pi.single idx₁ (1 : K) : Fin (n + 1) → K) ≠ 0 := fun h ↦ by
    have hval := congr_fun h idx₁; simp [Pi.single_eq_same] at hval
  have : Nontrivial P := ⟨⟨Projectivization.mk K (Pi.single idx₀ 1) hv₀,
    Projectivization.mk K (Pi.single idx₁ 1) hv₁, fun h ↦ by
      obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K _ _ hv₀ hv₁).mp h
      have hval := congr_fun hu idx₀
      simp [Pi.single_eq_same, Pi.single_eq_of_ne h01] at hval⟩⟩
  refine ⟨not_metrizableSpace_of_preirreducible_nontrivial, fun ν μ _ _ hclosed ↦ ?_⟩
  rw [tendstoTV_iff_tendsto_tvDist]
  exact TopologicalSpace.NoetherianSpace.tendsto_tvDist_of_tendsto_sSup_isClosed hclosed

/-- **Formal Disproof of Proposition 4.8 (`\label{pro1}`, `main.tex:803-813`) — Negated existential
form**: over every algebraically closed field `K` and `2 ≤ n`, there does NOT exist a sequence of
Borel probability measures `ν` and a Borel probability measure `μ` on `𝔸_K^n` (or `ℙ_K^n`) failing
weak convergence `TendstoWeak ν μ`. -/
theorem not_exists_prop48_zariski_counterexample
    (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ) (hn : 2 ≤ n)
    (S : Set (MvPolynomial (Fin n) K))
    (hS : {x : Fin n → K | ∀ p ∈ S, MvPolynomial.eval x p = 0}.Infinite)
    (Sproj : Set (MvPolynomial (Fin (n + 1)) K))
    (hShom : ∀ F ∈ Sproj, ∃ d, F.IsHomogeneous d)
    (hSproj : (MvPolynomial.projectiveZeroLocus K Sproj).Infinite) :
    (let : TopologicalSpace (Fin n → K) := MvPolynomial.zariskiTopology K (Fin n)
     let : MeasurableSpace (Fin n → K) := borel (Fin n → K)
     ¬ ∃ (ν : ℕ → Measure (Fin n → K)) (μ : Measure (Fin n → K)),
       (∀ m, IsProbabilityMeasure (ν m)) ∧ IsProbabilityMeasure μ ∧
       ¬ TendstoWeak ν μ) ∧
    (let P := Projectivization K (Fin (n + 1) → K)
     let : TopologicalSpace P := projectiveZariskiTopology K n
     let : MeasurableSpace P := borel P
     ¬ ∃ (ν : ℕ → Measure P) (μ : Measure P),
       (∀ m, IsProbabilityMeasure (ν m)) ∧ IsProbabilityMeasure μ ∧
       ¬ TendstoWeak ν μ) :=
  ⟨fun ⟨ν, μ, hν, hμ, hnot⟩ ↦
      hnot (prop48_zariski_affine_tendstoWeak_always K n hn S hS ν μ hν hμ),
   fun ⟨ν, μ, hν, hμ, hnot⟩ ↦
      hnot (prop48_zariski_projective_tendstoWeak_always K n hn Sproj hShom hSproj ν μ hν hμ)⟩

/-- **Formal Disproof of Proposition 5.8 (`main.tex:1113-1123`) — Negated existential form**:
over every algebraically closed field `K` and `2 ≤ n`, there does NOT exist a sequence of Borel
probability measures `ν` and a Borel probability measure `μ` on `𝔸_K^n` (or `ℙ_K^n`) converging
uniformly on all Zariski closed sets while failing total variation convergence `TendstoTV ν μ`. -/
theorem not_exists_prop58_zariski_counterexample
    (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ) (hn : 2 ≤ n)
    (S : Set (MvPolynomial (Fin n) K))
    (Sproj : Set (MvPolynomial (Fin (n + 1)) K)) :
    (let : TopologicalSpace (Fin n → K) := MvPolynomial.zariskiTopology K (Fin n)
     let : MeasurableSpace (Fin n → K) := borel (Fin n → K)
     ¬ ∃ (ν : ℕ → Measure (Fin n → K)) (μ : Measure (Fin n → K)),
       (∀ m, IsProbabilityMeasure (ν m)) ∧ IsProbabilityMeasure μ ∧
       Tendsto (fun m ↦ sSup {r : ℝ | ∃ F : Set (Fin n → K),
         IsClosed F ∧ r = |(ν m).real F - μ.real F|}) atTop (𝓝 0) ∧
       ¬ TendstoTV ν μ) ∧
    (let P := Projectivization K (Fin (n + 1) → K)
     let : TopologicalSpace P := projectiveZariskiTopology K n
     let : MeasurableSpace P := borel P
     ¬ ∃ (ν : ℕ → Measure P) (μ : Measure P),
       (∀ m, IsProbabilityMeasure (ν m)) ∧ IsProbabilityMeasure μ ∧
       Tendsto (fun m ↦ sSup {r : ℝ | ∃ F : Set P,
         IsClosed F ∧ r = |(ν m).real F - μ.real F|}) atTop (𝓝 0) ∧
       ¬ TendstoTV ν μ) :=
  ⟨fun ⟨ν, μ, hν, hμ, hcl, hnot⟩ ↦
      hnot ((prop58_zariski_affine_tendstoTV_of_uniform_closed K n hn S).2 ν μ hν hμ hcl),
   fun ⟨ν, μ, hν, hμ, hcl, hnot⟩ ↦
      hnot ((prop58_zariski_projective_tendstoTV_of_uniform_closed K n hn Sproj).2 ν μ hν hμ hcl)⟩

end DisproofProp58

end Papers.arxiv_2102_05840
