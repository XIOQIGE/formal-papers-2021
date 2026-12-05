module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Yan, Sharanjeet Kaur, Jeffery W. Banks,
   Jason E. Hicken, "Entropy-stable discontinuous Galerkin difference methods for hyperbolic
   conservation laws", arXiv:2103.03826 (v1), https://arxiv.org/abs/2103.03826. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03826.SquareMesh

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Quarter-Annulus Domain, Discrete $L^2$ Error, and 7-Node SBP-$\Gamma$ Operators

Formalization of the Section 5.3 domain and discrete $L^2$ error functional together with a
7-node diagonal-norm, diagonal-boundary SBP-$\Gamma$ operator on the 4-triangle mesh
`squareTriElem` (`\cite{crean:entropy2017}`, `\cite{Hicken2020entropy}`) supporting the joint
2D Euler + Ismail–Roe DGD construction in `IntendedDomain.lean`:
- Quarter-annulus domain $\Omega = \{(r, \theta) \mid 1 \le r \le 3,\, 0 \le \theta \le \pi/2\}$
  and positive-definite discrete $L^2$ norm (`template.tex:767, 783-786`).
- 7-node degree-$2$ exact positive-weight quadrature rule on each triangle `squareTriElem k`
  (interior centroid weight $1 / 8$, two 2-point Gauss–Legendre boundary nodes per edge of weight
  $1 / 48$).
- Explicit diagonal boundary operator `squareTri7BdyMatrix`, paired-face anti-symmetry
  $\mathsf{E}_{\mu,k,q} = -\mathsf{E}_{\mu,k',q'}$ across the periodic 4-triangle torus, explicit
  `IsMultidimSBPOperator` matrices `(Q₇, S₇, E₇, D₇)`, full-rank stacked prolongation
  `rank_stackedProlongationTranspose_squareTri7`, and global dense-norm SBP operator Theorem 2.

## Main declarations

- `Papers.«arxiv-2103.03826».quarterAnnulus`, `quarterAnnulus_nonempty`,
  `isCompact_quarterAnnulus`, `discreteL2Error`, `discreteL2Error_nonneg`,
  `discreteL2Error_eq_zero_iff`.
- `Papers.«arxiv-2103.03826».squareTri7Nodes`, `squareTri7Weights`,
  `isExactMvQuadrature_squareTri7`, `squareTri7BdyDiag`, `squareTri7BdyWeight`,
  `squareTri7Opp`, `squareTri7Opp_involutive`, `squareTri7BdyDiag_opp`, `squareTri7BdyWeight_opp`.
- `Papers.«arxiv-2103.03826».squareTri7BdyMatrix`, `squareTri7StiffMatrix`, `squareTri7SkewMatrix`,
  `squareTri7DerivMatrix`, `isMultidimSBPOperator_squareTri7`,
  `rank_stackedProlongationTranspose_squareTri7`, `squareTri7_thm2_dgd_isMultidimSBP`.

## Source correspondence

- `template.tex` (`arXiv:2103.03826v1`):
  Section 3.3 (`\label{thm:DGD_operators}`), Section 5.1 (`template.tex:700`), and Section 5.3
  (`template.tex:767, 783-786`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_03826

open Bornology MeasureTheory NumericalAnalysis.SummationByParts Set TauCeti
open scoped Matrix RealInnerProductSpace

/-! ### 1. Quarter-Annulus Domain and Discrete $L^2$ Error Norm (§5.3, `template.tex:767, 784`) -/

/-- Closed quarter-annulus domain
$\Omega = \{(x, y) \in \mathbb{R}^2 \mid x \ge 0,\, y \ge 0,\, 1 \le x^2 + y^2 \le 9\}$
(`template.tex:767`). -/
def quarterAnnulus : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 9}

theorem quarterAnnulus_def :
    quarterAnnulus = {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 9} := by rfl

@[simp, grind =] theorem mem_quarterAnnulus_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ quarterAnnulus ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 9 := by rfl

theorem quarterAnnulus_nonempty : quarterAnnulus.Nonempty := by
  refine ⟨WithLp.toLp 2 ![2, 0], ?_⟩
  rw [mem_quarterAnnulus_iff, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num

theorem isBounded_quarterAnnulus : Bornology.IsBounded quarterAnnulus := by
  refine isBounded_iff_forall_norm_le.2 ⟨3, fun x hx ↦ ?_⟩
  rw [mem_quarterAnnulus_iff] at hx
  exact (sq_le_sq₀ (norm_nonneg x) (by norm_num)).1 (by linarith [hx.2.2.2])

theorem isCompact_quarterAnnulus : IsCompact quarterAnnulus := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ isBounded_quarterAnnulus
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 |>.continuous
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 |>.continuous
  have hnorm : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := continuous_norm.pow 2
  have hset : quarterAnnulus = {x | 0 ≤ x 0} ∩ {x | 0 ≤ x 1} ∩
      {x | 1 ≤ ‖x‖ ^ 2} ∩ {x | ‖x‖ ^ 2 ≤ 9} := by
    ext x; simp [and_assoc]
  rw [hset]
  exact (((isClosed_le continuous_const hc0).inter (isClosed_le continuous_const hc1)).inter
    (isClosed_le continuous_const hnorm)).inter (isClosed_le hnorm continuous_const)

/-- Discrete $L^2$ quadrature error norm
$\sqrt{\sum_{k=1}^K (\bm{\rho}_k - \bm{\rho}_k^{\mathrm{exact}})^\top \hat{\mathsf{H}}_k
(\bm{\rho}_k - \bm{\rho}_k^{\mathrm{exact}})}$ (`template.tex:784`). -/
def discreteL2Error {K : ℕ} {n_q : Fin K → ℕ}
    (Hhat : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ)
    (ρNum ρExact : ∀ k : Fin K, Fin (n_q k) → ℝ) : ℝ :=
  Real.sqrt (∑ k : Fin K, (ρNum k - ρExact k) ⬝ᵥ (Hhat k *ᵥ (ρNum k - ρExact k)))

theorem discreteL2Error_def {K : ℕ} {n_q : Fin K → ℕ}
    (Hhat : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ)
    (ρNum ρExact : ∀ k : Fin K, Fin (n_q k) → ℝ) :
    discreteL2Error Hhat ρNum ρExact =
      Real.sqrt (∑ k : Fin K, (ρNum k - ρExact k) ⬝ᵥ (Hhat k *ᵥ (ρNum k - ρExact k))) := by rfl

theorem discreteL2Error_nonneg {K : ℕ} {n_q : Fin K → ℕ}
    (Hhat : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ)
    (ρNum ρExact : ∀ k : Fin K, Fin (n_q k) → ℝ) :
    0 ≤ discreteL2Error Hhat ρNum ρExact :=
  Real.sqrt_nonneg _

theorem discreteL2Error_eq_zero_iff {K : ℕ} {n_q : Fin K → ℕ}
    {Hhat : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ}
    (hH : ∀ k : Fin K, (Hhat k).PosDef)
    (ρNum ρExact : ∀ k : Fin K, Fin (n_q k) → ℝ) :
    discreteL2Error Hhat ρNum ρExact = 0 ↔ ρNum = ρExact := by
  have hnonneg : ∀ k : Fin K, 0 ≤ (ρNum k - ρExact k) ⬝ᵥ (Hhat k *ᵥ (ρNum k - ρExact k)) :=
    fun k ↦ by
      simpa only [star_trivial] using (hH k).posSemidef.dotProduct_mulVec_nonneg (ρNum k - ρExact k)
  constructor
  · intro hzero
    have hsum_le : ∑ k : Fin K, (ρNum k - ρExact k) ⬝ᵥ (Hhat k *ᵥ (ρNum k - ρExact k)) ≤ 0 := by
      rw [discreteL2Error_def, Real.sqrt_eq_zero'] at hzero
      exact hzero
    have hsum_eq : ∑ k : Fin K, (ρNum k - ρExact k) ⬝ᵥ (Hhat k *ᵥ (ρNum k - ρExact k)) = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun k _ ↦ hnonneg k)
    have heach := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg k).mp hsum_eq
    funext k
    by_contra hne
    have hpos : 0 < (ρNum k - ρExact k) ⬝ᵥ (Hhat k *ᵥ (ρNum k - ρExact k)) := by
      simpa only [star_trivial] using
        (Matrix.posDef_iff_dotProduct_mulVec.mp (hH k)).2 (sub_ne_zero.mpr hne)
    linarith [heach k (Finset.mem_univ k)]
  · rintro rfl
    simp [discreteL2Error_def]

/-! ### 2. 7-Node Exact Degree-2 Quadrature on `squareTriElem` -/

private def gMinus : ℝ := (1 - 1 / Real.sqrt 3) / 2
private def gPlus : ℝ := (1 + 1 / Real.sqrt 3) / 2

private lemma gMinus_add_gPlus : gMinus + gPlus = 1 := by
  dsimp [gMinus, gPlus]; ring

private lemma gMinus_sq_add_gPlus_sq : gMinus ^ 2 + gPlus ^ 2 = 2 / 3 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp [gMinus, gPlus]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hs]
  nlinarith [h3]

private lemma gMinus_bounds : 0 < gMinus ∧ gMinus < gPlus ∧ gPlus < 1 := by
  have hsqrt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv1 : 1 / Real.sqrt 3 < 1 := (div_lt_one (by positivity)).2 hsqrt1
  have hinv0 : 0 < 1 / Real.sqrt 3 := by positivity
  dsimp [gMinus, gPlus]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Reference 7-node SBP-$\Gamma$ quadrature nodes on `squareTriElem 0`. -/
def squareTri7Nodes₀ : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1 / 2, 1 / 6]
  | 1 => WithLp.toLp 2 ![gMinus, 0]
  | 2 => WithLp.toLp 2 ![gPlus, 0]
  | 3 => WithLp.toLp 2 ![1 - gMinus / 2, gMinus / 2]
  | 4 => WithLp.toLp 2 ![1 - gPlus / 2, gPlus / 2]
  | 5 => WithLp.toLp 2 ![gPlus / 2, gPlus / 2]
  | 6 => WithLp.toLp 2 ![gMinus / 2, gMinus / 2]

theorem squareTri7Nodes₀_eq (q : Fin 7) :
    squareTri7Nodes₀ q = match q with
      | 0 => WithLp.toLp 2 ![1 / 2, 1 / 6]
      | 1 => WithLp.toLp 2 ![(1 - 1 / Real.sqrt 3) / 2, 0]
      | 2 => WithLp.toLp 2 ![(1 + 1 / Real.sqrt 3) / 2, 0]
      | 3 => WithLp.toLp 2 ![1 - (1 - 1 / Real.sqrt 3) / 4, (1 - 1 / Real.sqrt 3) / 4]
      | 4 => WithLp.toLp 2 ![1 - (1 + 1 / Real.sqrt 3) / 4, (1 + 1 / Real.sqrt 3) / 4]
      | 5 => WithLp.toLp 2 ![(1 + 1 / Real.sqrt 3) / 4, (1 + 1 / Real.sqrt 3) / 4]
      | 6 => WithLp.toLp 2 ![(1 - 1 / Real.sqrt 3) / 4, (1 - 1 / Real.sqrt 3) / 4] := by
  fin_cases q <;> ext i <;> fin_cases i <;> dsimp [squareTri7Nodes₀, gMinus, gPlus] <;> ring

/-- 7-node SBP-$\Gamma$ quadrature nodes on triangle `k : Fin 4` (`\cite{Hicken2020entropy}`). -/
def squareTri7Nodes (k : Fin 4) (q : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  rotPow k (squareTri7Nodes₀ q)

theorem squareTri7Nodes_def (k : Fin 4) (q : Fin 7) :
    squareTri7Nodes k q = rotPow k (squareTri7Nodes₀ q) := by rfl

/-- Positive 7-node degree-2 quadrature weights (`1/8` at centroid, `1/48` at edge Gauss points). -/
def squareTri7Weights : Fin 4 → Fin 7 → ℝ
  | _, 0 => 1 / 8
  | _, _ => 1 / 48

@[simp] theorem squareTri7Weights_zero (k : Fin 4) : squareTri7Weights k 0 = 1 / 8 := by rfl

theorem squareTri7Weights_pos (k : Fin 4) (q : Fin 7) : 0 < squareTri7Weights k q := by
  fin_cases q <;> norm_num [squareTri7Weights]

theorem squareTri7Weights_eq (k : Fin 4) (q : Fin 7) :
    squareTri7Weights k q = if q = 0 then 1 / 8 else 1 / 48 := by
  fin_cases q <;> rfl

private lemma mem_closure_squareTriElem_zero_of_le {x : EuclideanSpace ℝ (Fin 2)}
    (h1 : 0 ≤ x 1) (h2 : x 0 + x 1 ≤ 1) (h3 : x 1 ≤ x 0) :
    x ∈ closure (squareTriElem 0) := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 6]
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mul_pos hε (by positivity : (0 : ℝ) < 1 / (‖c - x‖ + 1)))
  let t : ℝ := 1 / ((n : ℝ) + 1)
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]; rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  let y : EuclideanSpace ℝ (Fin 2) := x + t • (c - x)
  have hy0 : y 0 = (1 - t) * x 0 + t * (1 / 2) := by
    simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    change x 0 + t * (1 / 2 - x 0) = _; ring
  have hy1 : y 1 = (1 - t) * x 1 + t * (1 / 6) := by
    simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    change x 1 + t * (1 / 6 - x 1) = _; ring
  have hy_mem : y ∈ squareTriElem 0 := by
    rw [mem_squareTriElem_zero_iff, hy0, hy1]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hdist : dist x y < ε := by
    rw [dist_eq_norm, show x - y = -(t • (c - x)) by simp only [y]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg ht0.le]
    have hmul : t * ‖c - x‖ < t * (‖c - x‖ + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one _) ht0
    have hlt : t * (‖c - x‖ + 1) < ε := by
      have hn' : t < ε * (1 / (‖c - x‖ + 1)) := hn
      calc t * (‖c - x‖ + 1)
          < (ε * (1 / (‖c - x‖ + 1))) * (‖c - x‖ + 1) :=
            mul_lt_mul_of_pos_right hn' (by positivity)
        _ = ε := by field_simp
    exact hmul.trans hlt
  exact ⟨y, hy_mem, hdist⟩

private lemma squareTri7Nodes₀_mem_closure (q : Fin 7) :
    squareTri7Nodes₀ q ∈ closure (squareTriElem 0) := by
  obtain ⟨hm0, hmp, hp1⟩ := gMinus_bounds
  refine mem_closure_squareTriElem_zero_of_le ?_ ?_ ?_ <;> fin_cases q <;>
    dsimp [squareTri7Nodes₀] <;> linarith

theorem squareTri7Nodes_mem_closure (k : Fin 4) (q : Fin 7) :
    squareTri7Nodes k q ∈ closure (squareTriElem k) := by
  have him : (rotPow k).toHomeomorph '' squareTriElem 0 = squareTriElem k := by
    ext x; simp only [Set.mem_image]
    refine ⟨?_, fun hx ↦ ⟨(rotPow k).symm x, (mem_squareTriElem_symm_iff k x).1 hx,
      AffineIsometryEquiv.apply_symm_apply _ _⟩⟩
    rintro ⟨y, hy, rfl⟩; exact (mem_squareTriElem_symm_iff k _).2 (by simpa using hy)
  rw [squareTri7Nodes_def, ← him, ← (rotPow k).toHomeomorph.image_closure]
  exact ⟨squareTri7Nodes₀ q, squareTri7Nodes₀_mem_closure q, rfl⟩

private lemma setIntegral_squareTriElem_zero (f : ℝ → ℝ → ℝ)
    (hf : Continuous fun z : ℝ × ℝ ↦ f z.1 z.2) :
    ∫ x in squareTriElem 0, f (x 0) (x 1) =
      ∫ y in (0 : ℝ)..(1 / 2), ∫ x in y..(1 - y), f x y := by
  let e1 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ := e1.trans (MeasurableEquiv.prodComm)
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
      ((volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2)))
  let T : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 + z.1 < 1}
  have hpre : e ⁻¹' T = squareTriElem 0 := by
    ext x; change (0 < x 1 ∧ x 1 < x 0 ∧ x 0 + x 1 < 1) ↔ x ∈ squareTriElem 0
    rw [mem_squareTriElem_zero_iff]; tauto
  have hset : ∫ x in squareTriElem 0, f (x 0) (x 1) =
      ∫ z in T, f z.2 z.1 ∂(volume.prod volume) := by
    rw [← hpre, ← he_mp.setIntegral_preimage_emb e.measurableEmbedding]; rfl
  have hT_meas : MeasurableSet T := by
    have : T = {z : ℝ × ℝ | 0 < z.1} ∩ {z : ℝ × ℝ | z.1 < z.2} ∩
        {z : ℝ × ℝ | z.2 + z.1 < 1} := by ext z; simp [T, and_assoc]
    rw [this]; exact ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)).inter
      (measurableSet_lt (measurable_snd.add measurable_fst) measurable_const)
  have hT_bdd : IsBounded T := isBounded_iff_forall_norm_le.2 ⟨2, fun z hz ↦ by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2.1, hz.2.2]⟩)
      (abs_le.2 ⟨by linarith [hz.1, hz.2.1], by linarith [hz.1, hz.2.2]⟩)⟩
  have hT_int : IntegrableOn (fun z : ℝ × ℝ ↦ f z.2 z.1) T (volume.prod volume) :=
    ((hf.comp (continuous_snd.prodMk continuous_fst)).continuousOn.integrableOn_compact
      hT_bdd.isCompact_closure).mono_set subset_closure
  rw [hset, ← integral_indicator hT_meas, integral_prod _ (hT_int.integrable_indicator hT_meas)]
  have hslice : ∀ y : ℝ, (∫ x : ℝ, T.indicator (fun z : ℝ × ℝ ↦ f z.2 z.1) (y, x)) =
      (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun y ↦ ∫ x in y..(1 - y), f x y) y := fun y ↦ by
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le (by linarith [hy.2])]
      have hsub : (fun x : ℝ ↦ T.indicator (fun z : ℝ × ℝ ↦ f z.2 z.1) (y, x)) =
          (Set.Ioo y (1 - y)).indicator (fun x ↦ f x y) := by
        ext x; simp only [Set.indicator_apply, T, Set.mem_ofPred_eq, Set.mem_Ioo]
        split_ifs with h1 h2 h2 <;> [rfl; exact absurd ⟨h1.2.1, by linarith [h1.2.2]⟩ h2;
          exact absurd ⟨hy.1, h2.1, by linarith [h2.2]⟩ h1; rfl]
      rw [hsub, integral_indicator measurableSet_Ioo, integral_Ioc_eq_integral_Ioo]
    · rw [Set.indicator_of_notMem hy]
      have h0 : (fun x : ℝ ↦ T.indicator (fun z : ℝ × ℝ ↦ f z.2 z.1) (y, x)) = 0 := by
        ext x; simp only [Set.indicator_apply, T, Set.mem_ofPred_eq, Pi.zero_apply]
        split_ifs with h1
        · exact absurd ⟨h1.1, by linarith [h1.2.1, h1.2.2]⟩ hy
        · rfl
      rw [h0]; simp
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma integral_squareTriElem_zero_monomial_exact {a b : ℕ} (hab : a + b ≤ 2) :
    ∫ x in squareTriElem 0, (x 0 ^ a * x 1 ^ b) =
      (match a, b with
      | 0, 0 => 1 / 4 | 0, 1 => 1 / 24 | 0, 2 => 1 / 96
      | 1, 0 => 1 / 8 | 1, 1 => 1 / 48 | 2, 0 => 7 / 96 | _, _ => 0) := by
  rw [setIntegral_squareTriElem_zero (fun x y ↦ x ^ a * y ^ b) (by fun_prop)]
  have hinner : ∀ y : ℝ, (∫ x in y..(1 - y), x ^ a * y ^ b) =
      (((1 - y) ^ (a + 1) - y ^ (a + 1)) / ((a : ℝ) + 1)) * y ^ b := fun y ↦ by
    rw [intervalIntegral.integral_mul_const]
    congr 1
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x ^ (a + 1) / ((a : ℝ) + 1)) (fun x _ ↦ ?_)
      ((continuous_pow a).intervalIntegrable y (1 - y))).trans (sub_div _ _ _).symm
    have hne : (a : ℝ) + 1 ≠ 0 := by positivity
    refine ((hasDerivAt_pow (a + 1) x).div_const ((a : ℝ) + 1)).congr_deriv ?_
    push_cast; field_simp [hne]
  simp_rw [hinner]
  have h_eval : ∀ (F f : ℝ → ℝ), Continuous f →
      (∀ y, HasDerivAt F (f y) y) → (∫ y in (0 : ℝ)..(1 / 2), f y) = F (1 / 2) - F 0 :=
    fun F f hcf hF ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF y)
      (hcf.intervalIntegrable 0 (1 / 2))
  have ha2 : a ≤ 2 := by omega
  have hb2 : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> try omega
  · rw [h_eval (fun y ↦ y - y ^ 2) _ (by fun_prop) (fun y ↦ by
      simpa [sub_mul] using ((hasDerivAt_id y).fun_sub (hasDerivAt_pow 2 y)).congr_deriv (by ring))]
    norm_num
  · rw [h_eval (fun y ↦ y ^ 2 / 2 - 2 * y ^ 3 / 3) _ (by fun_prop) (fun y ↦
      (((hasDerivAt_pow 2 y).div_const 2).fun_sub
        (((hasDerivAt_pow 3 y).const_mul 2).div_const 3)).congr_deriv (by ring))]
    norm_num
  · rw [h_eval (fun y ↦ y ^ 3 / 3 - y ^ 4 / 2) _ (by fun_prop) (fun y ↦
      (((hasDerivAt_pow 3 y).div_const 3).fun_sub
        ((hasDerivAt_pow 4 y).div_const 2)).congr_deriv (by ring))]
    norm_num
  · rw [h_eval (fun y ↦ y / 2 - y ^ 2 / 2) _ (by fun_prop) (fun y ↦
      (((hasDerivAt_id y).div_const 2).fun_sub
        ((hasDerivAt_pow 2 y).div_const 2)).congr_deriv (by ring))]
    norm_num
  · rw [h_eval (fun y ↦ y ^ 2 / 4 - y ^ 3 / 3) _ (by fun_prop) (fun y ↦
      (((hasDerivAt_pow 2 y).div_const 4).fun_sub
        ((hasDerivAt_pow 3 y).div_const 3)).congr_deriv (by ring))]
    norm_num
  · rw [h_eval (fun y ↦ -((1 - y) ^ 4) / 12 - y ^ 4 / 12) _ (by fun_prop) (fun y ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
        simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
      exact (((((h1.pow 4).neg).div_const 12).fun_sub
        ((hasDerivAt_pow 4 y).div_const 12))).congr_deriv (by ring))]
    norm_num

private lemma quad7_zero_monomial {a b : ℕ} (hab : a + b ≤ 2) :
    (∑ q : Fin 7, squareTri7Weights 0 q *
        (squareTri7Nodes₀ q 0 ^ a * squareTri7Nodes₀ q 1 ^ b)) =
      ∫ x in squareTriElem 0, (x 0 ^ a * x 1 ^ b) := by
  rw [integral_squareTriElem_zero_monomial_exact hab]
  have hs := gMinus_add_gPlus
  have hsq := gMinus_sq_add_gPlus_sq
  have ha2 : a ≤ 2 := by omega
  have hb2 : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> try omega
  all_goals
    simp only [Fin.sum_univ_seven, squareTri7Weights, squareTri7Nodes₀,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

private def rotCoord7 : Fin 4 → Fin 2 → MvPolynomial (Fin 2) ℝ
  | 0 => ![MvPolynomial.X 0, MvPolynomial.X 1]
  | 1 => ![1 - MvPolynomial.X 1, MvPolynomial.X 0]
  | 2 => ![1 - MvPolynomial.X 0, 1 - MvPolynomial.X 1]
  | 3 => ![MvPolynomial.X 1, 1 - MvPolynomial.X 0]

private def rotPoly7 (k : Fin 4) (P : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval (rotCoord7 k) P

private lemma evalMvPoly_rotPoly7 (k : Fin 4) (P : MvPolynomial (Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    evalMvPoly (rotPoly7 k P) y = evalMvPoly P (rotPow k y) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rotPoly7, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, evalMvPoly_C]
  | add p q hp hq =>
    rw [rotPoly7, map_add, evalMvPoly_add, ← rotPoly7, ← rotPoly7, hp, hq, evalMvPoly_add]
  | mul_X p i hp =>
    rw [rotPoly7, map_mul, evalMvPoly_mul, ← rotPoly7, hp, evalMvPoly_mul, evalMvPoly_X]
    congr 1; fin_cases k <;> fin_cases i <;> simp [rotCoord7]

private lemma rotPoly7_mem_restrictTotalDegree {d_deg : ℕ} (k : Fin 4)
    {P : MvPolynomial (Fin 2) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d_deg) :
    rotPoly7 k P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d_deg := by
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨s, hs_deg, rfl⟩ := hs
    have hdeg : s 0 + s 1 ≤ d_deg := by
      have hd : s.degree ≤ d_deg := by simpa [Set.mem_ofPred_eq] using hs_deg
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    have hmon : MvPolynomial.monomial s (1 : ℝ) =
        MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1 := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    have hrot_deg : ∀ i : Fin 2, (rotCoord7 k i).totalDegree ≤ 1 := fun i ↦ by
      fin_cases k <;> fin_cases i <;> simp only [rotCoord7]
      all_goals
        first
        | exact (MvPolynomial.totalDegree_X _).le
        | exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
            (MvPolynomial.totalDegree_X _).le)
    dsimp only
    rw [rotPoly7, hmon, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add
      ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hrot_deg 0)))
      ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hrot_deg 1))) |>.trans
        (by nlinarith))
  | zero => simp [rotPoly7]
  | add _ _ _ _ hp hq => simp only [rotPoly7, map_add]; exact Submodule.add_mem _ hp hq
  | smul r _ _ hp => simp only [rotPoly7, map_smul]; exact Submodule.smul_mem _ r hp

private lemma isExactMvQuadrature_squareTri7_zero :
    IsExactMvQuadrature (squareTriElem 0) (squareTri7Nodes 0) (squareTri7Weights 0) 2 := by
  refine ⟨squareTri7Nodes_mem_closure 0, squareTri7Weights_pos 0, fun P hP ↦ ?_⟩
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨s, hs_deg, rfl⟩ := hs
    have hdeg : s 0 + s 1 ≤ 2 := by
      have hd : s.degree ≤ 2 := by simpa [Set.mem_ofPred_eq] using hs_deg
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    have heval : ∀ x : EuclideanSpace ℝ (Fin 2),
        evalMvPoly (MvPolynomial.monomial s (1 : ℝ)) x = x 0 ^ s 0 * x 1 ^ s 1 := fun x ↦ by
      rw [evalMvPoly_def, MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (by simp),
        Fin.prod_univ_two]
    simp_rw [heval]
    simpa only [squareTri7Nodes_def, rotPow_zero_apply] using quad7_zero_monomial hdeg
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [evalMvPoly_add, mul_add, Finset.sum_add_distrib]
    have hbdd := (isFinitePerimeterDomain_squareTriElem 0).isBounded
    rw [hf, hg, ← integral_add
      ((contDiff_evalMvPoly f).continuous.continuousOn.integrableOn_compact
        hbdd.isCompact_closure |>.mono_set subset_closure)
      ((contDiff_evalMvPoly g).continuous.continuousOn.integrableOn_compact
        hbdd.isCompact_closure |>.mono_set subset_closure)]
  | smul r f _ hf =>
    have hlhs : ∑ q : Fin 7,
          squareTri7Weights 0 q * evalMvPoly (r • f) (squareTri7Nodes 0 q) =
        r * ∑ q : Fin 7, squareTri7Weights 0 q * evalMvPoly f (squareTri7Nodes 0 q) := by
      simp only [evalMvPoly_smul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs, hf]; simp only [evalMvPoly_smul, integral_const_mul]

/-- Degree-$2p = 2$ exact positive-weight 7-node SBP-$\Gamma$ quadrature on every triangle
`squareTriElem k`. -/
theorem isExactMvQuadrature_squareTri7 (k : Fin 4) :
    IsExactMvQuadrature (squareTriElem k) (squareTri7Nodes k) (squareTri7Weights k) (2 * 1) := by
  refine ⟨squareTri7Nodes_mem_closure k, squareTri7Weights_pos k, fun P hP ↦ ?_⟩
  have hpre : (rotPow k) ⁻¹' squareTriElem k = squareTriElem 0 := by
    ext y; rw [Set.mem_preimage, mem_squareTriElem_symm_iff, AffineIsometryEquiv.symm_apply_apply]
  have hint_eq : ∫ x in squareTriElem k, evalMvPoly P x =
      ∫ y in squareTriElem 0, evalMvPoly (rotPoly7 k P) y := by
    rw [← hpre, ← (AffineIsometryEquiv.measurePreserving (rotPow k)).setIntegral_preimage_emb
      (rotPow k).toHomeomorph.measurableEmbedding]
    exact setIntegral_congr_fun (hpre ▸ (isFinitePerimeterDomain_squareTriElem 0).measurableSet)
      fun y _ ↦ (evalMvPoly_rotPoly7 k P y).symm
  have hsum_eq : ∑ q : Fin 7, squareTri7Weights k q * evalMvPoly P (squareTri7Nodes k q) =
      ∑ q : Fin 7,
        squareTri7Weights 0 q * evalMvPoly (rotPoly7 k P) (squareTri7Nodes 0 q) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hw : squareTri7Weights k q = squareTri7Weights 0 q := by fin_cases q <;> rfl
    rw [hw, squareTri7Nodes_def, squareTri7Nodes_def, rotPow_zero_apply, evalMvPoly_rotPoly7]
  rw [hint_eq, hsum_eq]
  exact isExactMvQuadrature_squareTri7_zero.exact
    (rotPoly7_mem_restrictTotalDegree k (by simpa using hP))

/-! ### 3. Diagonal SBP-$\Gamma$ Boundary Operator, Paired Involution, and Theorem 2 -/

private def squareTri7BdyDiag₀ : Fin 2 → Fin 7 → ℝ
  | 0 => ![0, 0, 0, 1 / 4, 1 / 4, -1 / 4, -1 / 4]
  | 1 => ![0, -1 / 2, -1 / 2, 1 / 4, 1 / 4, 1 / 4, 1 / 4]

/-- Diagonal entries $(\mathsf{E}_{\mu,k})_{qq}$ of the boundary matrix on triangle `k : Fin 4`
along direction `μ : Fin 2` (`0` at interior centroid, normal-scaled Gauss edge weights on the
6 boundary nodes). -/
def squareTri7BdyDiag (k : Fin 4) (μ : Fin 2) (q : Fin 7) : ℝ :=
  match k, μ with
  | 0, 0 => squareTri7BdyDiag₀ 0 q
  | 0, 1 => squareTri7BdyDiag₀ 1 q
  | 1, 0 => -squareTri7BdyDiag₀ 1 q
  | 1, 1 => squareTri7BdyDiag₀ 0 q
  | 2, 0 => -squareTri7BdyDiag₀ 0 q
  | 2, 1 => -squareTri7BdyDiag₀ 1 q
  | 3, 0 => squareTri7BdyDiag₀ 1 q
  | 3, 1 => -squareTri7BdyDiag₀ 0 q

/-- Positive edge-quadrature normal-dissipation weight $b_{k,q} = L_e / 2$ at boundary node `q`
(`0` at interior node `q = 0`, `1/2` on horizontal/vertical edges, `1/(2 * √2)` on diagonals). -/
def squareTri7BdyWeight : Fin 7 → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 1 / 2
  | 3 => 1 / (2 * Real.sqrt 2)
  | 4 => 1 / (2 * Real.sqrt 2)
  | 5 => 1 / (2 * Real.sqrt 2)
  | 6 => 1 / (2 * Real.sqrt 2)

theorem squareTri7BdyWeight_nonneg (q : Fin 7) : 0 ≤ squareTri7BdyWeight q := by
  fin_cases q <;> simp [squareTri7BdyWeight]

theorem squareTri7BdyWeight_pos_of_ne_zero {q : Fin 7} (hq : q ≠ 0) :
    0 < squareTri7BdyWeight q := by
  fin_cases q
  · exact absurd rfl hq
  all_goals simp [squareTri7BdyWeight]

theorem squareTri7BdyWeight_eq (q : Fin 7) :
    squareTri7BdyWeight q =
      (match q with
      | 0 => 0
      | 1 => 1 / 2
      | 2 => 1 / 2
      | _ => 1 / (2 * Real.sqrt 2)) := by
  fin_cases q <;> rfl

/-- Opposite-node pairing involution `(k, q) ↦ (k', q')` across interior diagonals and periodic
outer edges of the 4-triangle square torus. -/
def squareTri7Opp : Fin 4 × Fin 7 → Fin 4 × Fin 7
  | (k, 0) => (k, 0)
  | (k, 1) => (k + 2, 2)
  | (k, 2) => (k + 2, 1)
  | (k, 3) => (k + 1, 6)
  | (k, 4) => (k + 1, 5)
  | (k, 5) => (k - 1, 4)
  | (k, 6) => (k - 1, 3)

theorem squareTri7Opp_eq (kq : Fin 4 × Fin 7) :
    squareTri7Opp kq =
      (match kq with
      | (k, 0) => (k, 0)
      | (k, 1) => (k + 2, 2)
      | (k, 2) => (k + 2, 1)
      | (k, 3) => (k + 1, 6)
      | (k, 4) => (k + 1, 5)
      | (k, 5) => (k - 1, 4)
      | (k, 6) => (k - 1, 3)) := by
  rcases kq with ⟨k, q⟩; fin_cases q <;> rfl

theorem squareTri7Opp_involutive : Function.Involutive squareTri7Opp := by
  intro ⟨k, q⟩
  fin_cases k <;> fin_cases q <;> rfl

theorem squareTri7BdyDiag_opp (k : Fin 4) (μ : Fin 2) (q : Fin 7) :
    squareTri7BdyDiag (squareTri7Opp (k, q)).1 μ (squareTri7Opp (k, q)).2 =
      -squareTri7BdyDiag k μ q := by
  have hm1 : (-1 : Fin 4) = 3 := rfl
  fin_cases k <;> fin_cases μ <;> fin_cases q <;>
    simp [squareTri7Opp, hm1, squareTri7BdyDiag, squareTri7BdyDiag₀] <;> norm_num

theorem squareTri7BdyWeight_opp (k : Fin 4) (q : Fin 7) :
    squareTri7BdyWeight (squareTri7Opp (k, q)).2 = squareTri7BdyWeight q := by
  fin_cases k <;> fin_cases q <;> rfl

@[simp] theorem squareTri7BdyDiag_zero (k : Fin 4) (μ : Fin 2) :
    squareTri7BdyDiag k μ 0 = 0 := by
  fin_cases k <;> fin_cases μ <;> simp [squareTri7BdyDiag, squareTri7BdyDiag₀]

private lemma pderiv_monomial2D (μ : Fin 2) (a b : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    evalMvPoly (MvPolynomial.pderiv μ (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)) x =
      if μ = 0 then (a : ℝ) * (x 0 ^ (a - 1) * x 1 ^ b)
      else (b : ℝ) * (x 0 ^ a * x 1 ^ (b - 1)) := by
  have hμ : μ = 0 ∨ μ = 1 := by omega
  rcases hμ with rfl | rfl
  · rw [evalMvPoly_def, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide)]
    simp only [map_add, map_mul, map_natCast, map_pow, MvPolynomial.eval_X, map_one, map_zero,
      ↓reduceIte]
    ring
  · rw [evalMvPoly_def, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by decide),
      Pi.single_eq_same]
    simp only [map_add, map_mul, map_natCast, map_pow, MvPolynomial.eval_X, map_one, map_zero,
      Fin.isValue, one_ne_zero, ↓reduceIte]
    ring

private lemma pderiv_monomial2D_zero (a b : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    evalMvPoly (MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)) x =
      (a : ℝ) * (x 0 ^ (a - 1) * x 1 ^ b) := by
  simpa using pderiv_monomial2D 0 a b x

private lemma pderiv_monomial2D_one (a b : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    evalMvPoly (MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)) x =
      (b : ℝ) * (x 0 ^ a * x 1 ^ (b - 1)) := by
  simpa using pderiv_monomial2D 1 a b x

private lemma bdy7_zero_monomial {a b : ℕ} (hab : a + b ≤ 2) (μ : Fin 2) :
    (∑ q : Fin 7, squareTri7BdyDiag 0 μ q *
        (squareTri7Nodes₀ q 0 ^ a * squareTri7Nodes₀ q 1 ^ b)) =
      ∫ x in squareTriElem 0,
        evalMvPoly (MvPolynomial.pderiv μ (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)) x := by
  have hs := gMinus_add_gPlus
  have hsq := gMinus_sq_add_gPlus_sq
  have hI00 : ∫ x in squareTriElem 0, x 0 ^ 0 * x 1 ^ 0 = 1 / 4 := by
    have h := integral_squareTriElem_zero_monomial_exact (by omega : 0 + 0 ≤ 2)
    dsimp only at h; simpa only [pow_zero, mul_one] using h
  have hI01 : ∫ x in squareTriElem 0, x 0 ^ 0 * x 1 ^ 1 = 1 / 24 := by
    have h := integral_squareTriElem_zero_monomial_exact (by omega : 0 + 1 ≤ 2)
    dsimp only at h; simpa only [pow_zero, pow_one, one_mul] using h
  have hI10 : ∫ x in squareTriElem 0, x 0 ^ 1 * x 1 ^ 0 = 1 / 8 := by
    have h := integral_squareTriElem_zero_monomial_exact (by omega : 1 + 0 ≤ 2)
    dsimp only at h; simpa only [pow_zero, pow_one, mul_one] using h
  have hμ : μ = 0 ∨ μ = 1 := by omega
  have ha2 : a ≤ 2 := by omega
  have hb2 : b ≤ 2 := by omega
  rcases hμ with rfl | rfl
  · simp_rw [pderiv_monomial2D_zero, integral_const_mul]
    interval_cases a <;> interval_cases b <;> try omega
    all_goals
      try rw [hI00]
      try rw [hI01]
      try rw [hI10]
      rw [Fin.sum_univ_seven]
      dsimp only [squareTri7BdyDiag, squareTri7BdyDiag₀, squareTri7Nodes₀]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_num
    all_goals linarith
  · simp_rw [pderiv_monomial2D_one, integral_const_mul]
    interval_cases a <;> interval_cases b <;> try omega
    all_goals
      try rw [hI00]
      try rw [hI01]
      try rw [hI10]
      rw [Fin.sum_univ_seven]
      dsimp only [squareTri7BdyDiag, squareTri7BdyDiag₀, squareTri7Nodes₀]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_num
    all_goals linarith

private lemma bdy7_zero_poly {P : MvPolynomial (Fin 2) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2) (μ : Fin 2) :
    (∑ q : Fin 7, squareTri7BdyDiag 0 μ q * evalMvPoly P (squareTri7Nodes₀ q)) =
      ∫ x in squareTriElem 0, evalMvPoly (MvPolynomial.pderiv μ P) x := by
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨s, hs_deg, rfl⟩ := hs
    have hdeg : s 0 + s 1 ≤ 2 := by
      have hd : s.degree ≤ 2 := by simpa [Set.mem_ofPred_eq] using hs_deg
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    have hmon : MvPolynomial.monomial s (1 : ℝ) =
        MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1 := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    have hev : ∀ q : Fin 7,
        evalMvPoly (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1) (squareTri7Nodes₀ q) =
          squareTri7Nodes₀ q 0 ^ s 0 * squareTri7Nodes₀ q 1 ^ s 1 := fun q ↦ by
      rw [evalMvPoly_mul, evalMvPoly_pow, evalMvPoly_pow, evalMvPoly_X, evalMvPoly_X]
    dsimp only; rw [hmon]; simp_rw [hev]; exact bdy7_zero_monomial hdeg μ
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [evalMvPoly_add, mul_add, Finset.sum_add_distrib, map_add]
    have hbdd := (isFinitePerimeterDomain_squareTriElem 0).isBounded
    rw [hf, hg, ← integral_add
      ((contDiff_evalMvPoly _).continuous.continuousOn.integrableOn_compact
        hbdd.isCompact_closure |>.mono_set subset_closure)
      ((contDiff_evalMvPoly _).continuous.continuousOn.integrableOn_compact
        hbdd.isCompact_closure |>.mono_set subset_closure)]
  | smul r f _ hf =>
    have hlhs : ∑ q : Fin 7, squareTri7BdyDiag 0 μ q * evalMvPoly (r • f) (squareTri7Nodes₀ q) =
        r * ∑ q : Fin 7, squareTri7BdyDiag 0 μ q * evalMvPoly f (squareTri7Nodes₀ q) := by
      simp only [evalMvPoly_smul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsm : MvPolynomial.pderiv μ (r • f) = r • MvPolynomial.pderiv μ f := by
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, MvPolynomial.smul_eq_C_mul]
    rw [hlhs, hf, hsm]; simp only [evalMvPoly_smul, integral_const_mul]

private lemma rotPoly7_zero (k : Fin 4) : rotPoly7 k 0 = 0 := map_zero _
private lemma rotPoly7_one (k : Fin 4) : rotPoly7 k 1 = 1 := map_one _
private lemma rotPoly7_add (k : Fin 4) (p q : MvPolynomial (Fin 2) ℝ) :
    rotPoly7 k (p + q) = rotPoly7 k p + rotPoly7 k q := map_add _ _ _

private lemma rotPoly7_mul (k : Fin 4) (p q : MvPolynomial (Fin 2) ℝ) :
    rotPoly7 k (p * q) = rotPoly7 k p * rotPoly7 k q := map_mul _ _ _

private lemma rotPoly7_X (k : Fin 4) (i : Fin 2) :
    rotPoly7 k (MvPolynomial.X i) = rotCoord7 k i := MvPolynomial.aeval_X _ _

private lemma pderiv_rotCoord7 (k : Fin 4) (μ i : Fin 2) :
    MvPolynomial.pderiv μ (rotCoord7 k i) =
      match k, μ, i with
      | 0, 0, 0 => 1 | 0, 1, 1 => 1
      | 1, 0, 1 => 1 | 1, 1, 0 => -1
      | 2, 0, 0 => -1 | 2, 1, 1 => -1
      | 3, 0, 1 => -1 | 3, 1, 0 => 1
      | _, _, _ => 0 := by
  fin_cases k <;> fin_cases μ <;> fin_cases i <;> simp [rotCoord7, Derivation.map_one_eq_zero]

private lemma rotPoly7_pderiv (k : Fin 4) (μ : Fin 2) (P : MvPolynomial (Fin 2) ℝ) :
    rotPoly7 k (MvPolynomial.pderiv μ P) =
      match k, μ with
      | 0, 0 => MvPolynomial.pderiv 0 (rotPoly7 0 P)
      | 0, 1 => MvPolynomial.pderiv 1 (rotPoly7 0 P)
      | 1, 0 => -MvPolynomial.pderiv 1 (rotPoly7 1 P)
      | 1, 1 => MvPolynomial.pderiv 0 (rotPoly7 1 P)
      | 2, 0 => -MvPolynomial.pderiv 0 (rotPoly7 2 P)
      | 2, 1 => -MvPolynomial.pderiv 1 (rotPoly7 2 P)
      | 3, 0 => MvPolynomial.pderiv 1 (rotPoly7 3 P)
      | 3, 1 => -MvPolynomial.pderiv 0 (rotPoly7 3 P) := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have hμ : μ = 0 ∨ μ = 1 := by omega
  induction P using MvPolynomial.induction_on with
  | C a =>
    rcases hk with rfl | rfl | rfl | rfl <;> rcases hμ with rfl | rfl <;>
      simp [rotPoly7, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    rcases hk with rfl | rfl | rfl | rfl <;> rcases hμ with rfl | rfl <;>
      dsimp only at hp hq ⊢ <;> simp only [map_add, rotPoly7_add, hp, hq] <;> ring
  | mul_X p i hp =>
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hk with rfl | rfl | rfl | rfl <;> rcases hμ with rfl | rfl <;>
      rcases hi with rfl | rfl <;>
      (dsimp only at hp ⊢
       rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, rotPoly7_add, rotPoly7_mul,
         rotPoly7_mul, rotPoly7_X, hp]
       first | rw [Pi.single_eq_same, rotPoly7_one]
             | rw [Pi.single_eq_of_ne (by decide), rotPoly7_zero]
       rw [rotPoly7_mul, rotPoly7_X, MvPolynomial.pderiv_mul, pderiv_rotCoord7]
       simp only [mul_one, mul_zero, add_zero, mul_neg])
    all_goals ring

private lemma bdy7_poly_eq {k : Fin 4} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2) (μ : Fin 2) :
    (∑ q : Fin 7, squareTri7BdyDiag k μ q * evalMvPoly P (squareTri7Nodes k q)) =
      boundaryNormalIntegral (squareTriElem k) μ (evalMvPoly P) := by
  rw [← integral_evalMvPoly_pderiv_eq_boundaryNormalIntegral
    (isFinitePerimeterDomain_squareTriElem k)]
  have hpre : (rotPow k) ⁻¹' squareTriElem k = squareTriElem 0 := by
    ext y; rw [Set.mem_preimage, mem_squareTriElem_symm_iff, AffineIsometryEquiv.symm_apply_apply]
  have hint_eq : ∫ x in squareTriElem k, evalMvPoly (MvPolynomial.pderiv μ P) x =
      ∫ y in squareTriElem 0, evalMvPoly (rotPoly7 k (MvPolynomial.pderiv μ P)) y := by
    rw [← hpre, ← (AffineIsometryEquiv.measurePreserving (rotPow k)).setIntegral_preimage_emb
      (rotPow k).toHomeomorph.measurableEmbedding]
    exact setIntegral_congr_fun (hpre ▸ (isFinitePerimeterDomain_squareTriElem 0).measurableSet)
      fun y _ ↦ (evalMvPoly_rotPoly7 k (MvPolynomial.pderiv μ P) y).symm
  have hnodes : ∀ q : Fin 7, evalMvPoly P (squareTri7Nodes k q) =
      evalMvPoly (rotPoly7 k P) (squareTri7Nodes₀ q) := fun q ↦ by
    rw [squareTri7Nodes_def, ← evalMvPoly_rotPoly7]
  have hRP : rotPoly7 k P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 :=
    rotPoly7_mem_restrictTotalDegree k hP
  have h0 := bdy7_zero_poly hRP 0
  have h1 := bdy7_zero_poly hRP 1
  simp_rw [hnodes]
  rw [hint_eq, rotPoly7_pderiv]
  fin_cases k <;> fin_cases μ <;> dsimp only <;>
    simp only [squareTri7BdyDiag, evalMvPoly_neg, integral_neg, neg_mul, Finset.sum_neg_distrib]
  all_goals first
    | exact h0 | exact h1
    | exact congrArg Neg.neg h0 | exact congrArg Neg.neg h1

/-- Diagonal boundary operator $\mathsf{E}_{\mu,k}$ for the 7-node SBP-$\Gamma$ operator on
`squareTriElem k`. -/
def squareTri7BdyMatrix (k : Fin 4) (μ : Fin 2) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.diagonal (squareTri7BdyDiag k μ)

theorem squareTri7BdyMatrix_def (k : Fin 4) (μ : Fin 2) :
    squareTri7BdyMatrix k μ = Matrix.diagonal (squareTri7BdyDiag k μ) := by rfl

@[simp] theorem squareTri7BdyMatrix_apply (k : Fin 4) (μ : Fin 2) (q r : Fin 7) :
    squareTri7BdyMatrix k μ q r = if q = r then squareTri7BdyDiag k μ q else 0 := by
  simp [squareTri7BdyMatrix, Matrix.diagonal]

private lemma sbp7_V_G_inv (k : Fin 4) :
    let V := mvVandermonde monomialBasis2D1 (squareTri7Nodes k)
    let G := Vᵀ * V
    IsUnit G.det ∧ G * G⁻¹ = 1 ∧ G⁻¹ * G = 1 ∧ (G⁻¹)ᵀ = G⁻¹ := by
  let V := mvVandermonde monomialBasis2D1 (squareTri7Nodes k)
  let G := Vᵀ * V
  have hG_pos : G.PosDef := posDef_transpose_mul_mvVandermonde
    (isFinitePerimeterDomain_squareTriElem k).measurableSet
    (isFinitePerimeterDomain_squareTriElem k).isBounded
    (interior_squareTriElem_nonempty k) (isExactMvQuadrature_squareTri7 k) monomialBasis2D1
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 hG_pos.isUnit
  have hG_symm : Gᵀ = G := by simp [G]
  have hGinv_symm : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hG_symm]
  exact ⟨hG_det, Matrix.mul_nonsing_inv G hG_det, Matrix.nonsing_inv_mul G hG_det, hGinv_symm⟩

private def sbp7Matrices (k : Fin 4) (μ : Fin 2) :
    Matrix (Fin 7) (Fin 7) ℝ × Matrix (Fin 7) (Fin 7) ℝ :=
  let V := mvVandermonde monomialBasis2D1 (squareTri7Nodes k)
  let G := Vᵀ * V
  let E := squareTri7BdyMatrix k μ
  let H := Matrix.diagonal (squareTri7Weights k)
  let Mderiv := Matrix.of fun q i ↦
    evalMvPoly (MvPolynomial.pderiv μ (monomialBasis2D1 i).1) (squareTri7Nodes k q)
  let W := H * Mderiv
  let Y := W - (2⁻¹ : ℝ) • (E * V)
  let S := Y * G⁻¹ * Vᵀ - V * G⁻¹ * Yᵀ - V * G⁻¹ * (Vᵀ * Y) * G⁻¹ * Vᵀ
  let Q := S + (2⁻¹ : ℝ) • E
  (Q, S)

/-- Explicit stiffness matrix $\mathsf{Q}_{\mu,k}$ of the 7-node SBP-$\Gamma$ operator on
`squareTriElem k`. -/
def squareTri7StiffMatrix (k : Fin 4) (μ : Fin 2) : Matrix (Fin 7) (Fin 7) ℝ :=
  (sbp7Matrices k μ).1

/-- Explicit skew-symmetric volume matrix $\mathsf{S}_{\mu,k}$ of the 7-node SBP-$\Gamma$
operator on `squareTriElem k`. -/
def squareTri7SkewMatrix (k : Fin 4) (μ : Fin 2) : Matrix (Fin 7) (Fin 7) ℝ :=
  (sbp7Matrices k μ).2

/-- Explicit first-derivative matrix $\mathsf{D}_{\mu,k} = \mathsf{H}_k^{-1} \mathsf{Q}_{\mu,k}$
of the 7-node SBP-$\Gamma$ operator on `squareTriElem k`. -/
def squareTri7DerivMatrix (k : Fin 4) (μ : Fin 2) : Matrix (Fin 7) (Fin 7) ℝ :=
  (Matrix.diagonal (squareTri7Weights k))⁻¹ * squareTri7StiffMatrix k μ

/-- The explicit matrices `(squareTri7StiffMatrix, squareTri7SkewMatrix, squareTri7BdyMatrix,
squareTri7DerivMatrix)` form a diagonal-norm, diagonal-boundary degree-$1$ multidimensional
SBP-$\Gamma$ operator on every triangle `squareTriElem k` (`\cite{crean:entropy2017}`,
`\cite{Hicken2020entropy}`). -/
theorem isMultidimSBPOperator_squareTri7 (k : Fin 4) (μ : Fin 2) :
    IsMultidimSBPOperator (squareTriElem k) 1 μ (squareTri7Nodes k)
      (Matrix.diagonal (squareTri7Weights k)) (squareTri7StiffMatrix k μ)
      (squareTri7SkewMatrix k μ) (squareTri7BdyMatrix k μ) (squareTri7DerivMatrix k μ) := by
  have hΩ := isFinitePerimeterDomain_squareTriElem k
  have hq := isExactMvQuadrature_squareTri7 k
  obtain ⟨_, hG_mul, hGinv_mul, hGinv_symm⟩ := sbp7_V_G_inv k
  let V := mvVandermonde monomialBasis2D1 (squareTri7Nodes k)
  let G := Vᵀ * V
  let E := squareTri7BdyMatrix k μ
  let H := Matrix.diagonal (squareTri7Weights k)
  let Mderiv := Matrix.of fun q i ↦
    evalMvPoly (MvPolynomial.pderiv μ (monomialBasis2D1 i).1) (squareTri7Nodes k q)
  let W := H * Mderiv
  let Y := W - (2⁻¹ : ℝ) • (E * V)
  let S := squareTri7SkewMatrix k μ
  let Q := squareTri7StiffMatrix k μ
  let D := squareTri7DerivMatrix k μ
  let Ehat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    boundaryNormalIntegral (squareTriElem k) μ
      (fun x ↦ evalMvPoly ((monomialBasis2D1 i).1 * (monomialBasis2D1 j).1) x)
  have hEhat_symm : Ehatᵀ = Ehat := by
    ext i j; simp only [Matrix.transpose_apply, Ehat, Matrix.of_apply,
      mul_comm (monomialBasis2D1 j).1 (monomialBasis2D1 i).1]
  have hE_symm : Eᵀ = E := Matrix.diagonal_transpose _
  have hVEV : Vᵀ * E * V = Ehat := by
    ext i j
    have hij_deg : (monomialBasis2D1 i).1 * (monomialBasis2D1 j).1 ∈
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 := by
      have hi := (monomialBasis2D1 i).2; have hj := (monomialBasis2D1 j).2
      rw [MvPolynomial.mem_restrictTotalDegree] at hi hj ⊢
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hsum : (Vᵀ * E * V) i j = ∑ q : Fin 7, squareTri7BdyDiag k μ q *
        evalMvPoly ((monomialBasis2D1 i).1 * (monomialBasis2D1 j).1) (squareTri7Nodes k q) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, V, mvVandermonde_apply,
        E, squareTri7BdyMatrix_apply, evalMvPoly_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsum, bdy7_poly_eq hij_deg μ]
    rfl
  have hW_entry : ∀ q j, W q j = squareTri7Weights k q * Mderiv q j := fun q j ↦ by simp [W, H]
  have hVtW_symm : Vᵀ * W + (Vᵀ * W)ᵀ = Ehat := by
    ext i j
    have hdeg_ij : MvPolynomial.pderiv μ ((monomialBasis2D1 i).1 * (monomialBasis2D1 j).1) ∈
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ (2 * 1) := by
      have hi := (monomialBasis2D1 i).2; have hj := (monomialBasis2D1 j).2
      rw [MvPolynomial.mem_restrictTotalDegree] at hi hj ⊢
      have htot := MvPolynomial.totalDegree_mul (monomialBasis2D1 i).1 (monomialBasis2D1 j).1
      refine Finset.sup_le fun m hm ↦ ?_
      have hnz : ((monomialBasis2D1 i).1 * (monomialBasis2D1 j).1).coeff
          (m + Finsupp.single μ 1) ≠ 0 := fun hz ↦ by
        have hm' := MvPolynomial.coeff_pderiv (i := μ)
          ((monomialBasis2D1 i).1 * (monomialBasis2D1 j).1) m
        rw [hz, zero_mul] at hm'; exact MvPolynomial.mem_support_iff.1 hm hm'
      have hle : (m + Finsupp.single μ 1).degree ≤
          ((monomialBasis2D1 i).1 * (monomialBasis2D1 j).1).totalDegree :=
        Finset.le_sup (MvPolynomial.mem_support_iff.2 hnz)
      have hdeg : (m + Finsupp.single μ 1).degree = m.degree + 1 := by
        rw [map_add, Finsupp.degree_single]
      change m.degree ≤ 2 * 1; omega
    have hlhs : (Vᵀ * W + (Vᵀ * W)ᵀ) i j = ∑ q : Fin 7, squareTri7Weights k q *
        evalMvPoly (MvPolynomial.pderiv μ ((monomialBasis2D1 i).1 * (monomialBasis2D1 j).1))
          (squareTri7Nodes k q) := by
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply, hW_entry, V, Mderiv,
        mvVandermonde_apply, Matrix.of_apply, MvPolynomial.pderiv_mul, evalMvPoly_add,
        evalMvPoly_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hlhs, hq.exact hdeg_ij,
      integral_evalMvPoly_pderiv_eq_boundaryNormalIntegral hΩ μ]
    rfl
  have hVtY_skew : (Vᵀ * Y)ᵀ = -(Vᵀ * Y) := by
    have h1 : Vᵀ * Y = Vᵀ * W - (2⁻¹ : ℝ) • Ehat := by
      dsimp [Y]; rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc Vᵀ E V, hVEV]
    rw [← add_eq_zero_iff_eq_neg, h1, Matrix.transpose_sub, Matrix.transpose_smul, hEhat_symm]
    calc (Vᵀ * W)ᵀ - (2⁻¹ : ℝ) • Ehat + (Vᵀ * W - (2⁻¹ : ℝ) • Ehat)
        = (Vᵀ * W + (Vᵀ * W)ᵀ) - ((2⁻¹ : ℝ) + 2⁻¹) • Ehat := by rw [add_smul]; abel
      _ = 0 := by rw [hVtW_symm]; norm_num
  have hYtV : Yᵀ * V = -(Vᵀ * Y) := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using hVtY_skew
  have hGinv_symm' : (G⁻¹)ᵀ = G⁻¹ := hGinv_symm
  have hS_skew : Sᵀ = -S := by
    have hmid : (V * G⁻¹ * (Vᵀ * Y) * G⁻¹ * Vᵀ)ᵀ = -(V * G⁻¹ * (Vᵀ * Y) * G⁻¹ * Vᵀ) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [hYtV, hGinv_symm']; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    change (Y * G⁻¹ * Vᵀ - V * G⁻¹ * Yᵀ - V * G⁻¹ * (Vᵀ * Y) * G⁻¹ * Vᵀ)ᵀ = _
    rw [Matrix.transpose_sub, Matrix.transpose_sub, hmid]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hGinv_symm']
    change _ = -(Y * G⁻¹ * Vᵀ - V * G⁻¹ * Yᵀ - V * G⁻¹ * (Vᵀ * Y) * G⁻¹ * Vᵀ)
    simp only [Matrix.mul_assoc]
    abel
  have hSV : S * V = Y := by
    have h1 : Y * G⁻¹ * Vᵀ * V = Y := by
      rw [Matrix.mul_assoc (Y * G⁻¹), ← show G = Vᵀ * V from rfl, Matrix.mul_assoc Y,
        hGinv_mul, Matrix.mul_one]
    have h2 : V * G⁻¹ * Yᵀ * V = -(V * G⁻¹ * (Vᵀ * Y)) := by
      rw [Matrix.mul_assoc (V * G⁻¹), hYtV, Matrix.mul_neg]
    have h3 : V * G⁻¹ * (Vᵀ * Y) * G⁻¹ * Vᵀ * V = V * G⁻¹ * (Vᵀ * Y) := by
      rw [Matrix.mul_assoc (V * G⁻¹ * (Vᵀ * Y) * G⁻¹), ← show G = Vᵀ * V from rfl,
        Matrix.mul_assoc (V * G⁻¹ * (Vᵀ * Y)), hGinv_mul, Matrix.mul_one]
    change (Y * G⁻¹ * Vᵀ - V * G⁻¹ * Yᵀ - V * G⁻¹ * (Vᵀ * Y) * G⁻¹ * Vᵀ) * V = Y
    rw [Matrix.sub_mul, Matrix.sub_mul, h1, h2, h3]; abel
  have hH_posDef : H.PosDef := Matrix.PosDef.diagonal hq.weight_pos
  have hDV : D * V = Mderiv := by
    have hQV : Q * V = W := by
      change (S + (2⁻¹ : ℝ) • E) * V = W
      rw [Matrix.add_mul, hSV, Matrix.smul_mul]; dsimp [Y]; abel
    change H⁻¹ * Q * V = Mderiv
    rw [Matrix.mul_assoc, hQV, show W = H * Mderiv from rfl, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul H ((Matrix.isUnit_iff_isUnit_det H).1 hH_posDef.isUnit),
      Matrix.one_mul]
  rw [isMultidimSBPOperator_iff_basis hΩ.isBounded (b := monomialBasis2D1)]
  refine ⟨hq.nodes_mem_closure, fun i ↦ ?_, hH_posDef, rfl, rfl, hS_skew, hE_symm, fun i j ↦ ?_⟩
  · ext q; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, V, Mderiv, mvNodalEval_apply] using
      congr_fun (congr_fun hDV q) i
  · rw [Matrix.mul_assoc Vᵀ E V] at hVEV; have hent := congr_fun (congr_fun hVEV i) j
    dsimp only [V, E] at hent
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mvVandermonde_apply,
      squareTri7BdyMatrix_apply, Ehat, Matrix.of_apply, evalMvPoly_mul] at hent
    simpa [dotProduct, Matrix.mulVec, squareTri7BdyMatrix_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq] using hent

/-- Full rank $\mathrm{rank}([\mathsf{P}_0^\top, \dots, \mathsf{P}_3^\top]) = 4$ of the stacked
7-node prolongation matrices on the 4-triangle mesh. -/
theorem rank_stackedProlongationTranspose_squareTri7 :
    Matrix.rank (stackedProlongationTranspose fun k : Fin 4 ↦
      prolongationMatrix monomialBasis2D1 squareTriCentroids (squareStencil k)
        (squareTri7Nodes k)) = 4 := by
  let P : Fin 4 → Matrix (Fin 7) (Fin 4) ℝ := fun k ↦
    prolongationMatrix monomialBasis2D1 squareTriCentroids (squareStencil k) (squareTri7Nodes k)
  have hinj : Function.Injective (stackedProlongationTranspose P).vecMul := by
    refine (injective_iff_map_eq_zero (stackedProlongationTranspose P).vecMulLinear).2 fun u hu ↦ ?_
    have hP0 : ∀ k : Fin 4, P k *ᵥ u = 0 := fun k ↦ by
      ext q
      have hkq := congr_fun hu ⟨k, q⟩
      simpa [Matrix.vecMul, dotProduct, stackedProlongationTranspose_apply, Matrix.mulVec,
        mul_comm] using hkq
    ext k
    have hVinj := mulVec_mvVandermonde_injective
      (isFinitePerimeterDomain_squareTriElem k).measurableSet
      (isFinitePerimeterDomain_squareTriElem k).isBounded
      (interior_squareTriElem_nonempty k) (isExactMvQuadrature_squareTri7 k) monomialBasis2D1
    have hP_fact : mvVandermonde monomialBasis2D1 (squareTri7Nodes k) *ᵥ
        (dgdCoeffMatrix monomialBasis2D1 squareTriCentroids (squareStencil k) *ᵥ
          (stencilExtract (squareStencil k) *ᵥ u)) = 0 := by
      have hk0 := hP0 k
      dsimp only [P] at hk0
      rwa [prolongationMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hk0
    have hC0 : dgdCoeffMatrix monomialBasis2D1 squareTriCentroids (squareStencil k) *ᵥ
        (stencilExtract (squareStencil k) *ᵥ u) = 0 :=
      hVinj (by simpa only [Matrix.mulVec_zero] using hP_fact)
    have hVC := (centroidVandermonde_mul_dgdCoeffMatrix (Equiv.refl (Fin 3))
      (isUnit_gram_squareTri k).1).2
    have hZ0 : stencilExtract (squareStencil k) *ᵥ u = 0 := by
      have hm := congrArg
        (centroidVandermonde monomialBasis2D1 squareTriCentroids (squareStencil k) *ᵥ ·) hC0
      rwa [Matrix.mulVec_mulVec, hVC, Matrix.one_mulVec, Matrix.mulVec_zero] at hm
    have h0 := congr_fun hZ0 0
    rw [stencilExtract_mulVec_apply] at h0
    have hs0 : squareStencil k 0 = k := squareStencil_zero k
    rwa [hs0] at h0
  simpa using (Matrix.rank_eq_card_iff_vecMul_injective
    (B := stackedProlongationTranspose P)).mpr hinj

/-- Concrete 7-node SBP-$\Gamma$ instantiation of **Theorem 2** (`\label{thm:DGD_operators}`) over
`unitSquare = (0, 1)^2` for both coordinate directions `μ = 0, 1`. -/
theorem squareTri7_thm2_dgd_isMultidimSBP (μ : Fin 2) :
    IsMultidimSBPOperator unitSquare 1 μ squareTriCentroids
      (dgdMassMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil)
      (dgdStiffnessMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil μ)
      (dgdSkewMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil μ)
      (dgdBoundaryMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil μ)
      (dgdDerivMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil μ) :=
  isMultidimSBPOperator_dgdDerivMatrix squareTriElem unitSquare monomialBasis2D1
    squareTriCentroids squareStencil squareTri7Nodes squareTri7Weights
    isFinitePerimeterDomain_squareTriElem interior_squareTriElem_nonempty
    isFinitePerimeterDomain_unitSquare pairwise_aedisjoint_squareTriElem
    iUnion_squareTriElem_ae_eq_unitSquare squareTriCentroids_mem_closure
    (fun k ↦ (isUnit_gram_squareTri k).2) isExactMvQuadrature_squareTri7
    rank_stackedProlongationTranspose_squareTri7 μ

end Papers.arxiv_2103_03826
