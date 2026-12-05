module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiden A Bruen, "New identities for the
   Shannon function and applications", arXiv:2102.12692 (v1), https://arxiv.org/abs/2102.12692.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import Papers.arxiv_2102_12692.EntropyPrelims

import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Extensions of a Binary Symmetric Channel and Product Channel Capacity

Channel matrices, the $n$-fold parallel memoryless extension `dmcExtend n` (Figure 1,
`\label{figure:nCopiesOfC}`), Theorem `\label{theorem:XYInputOutput}` (a)–(d), the $n = 2$
conditional entropy example, and the Section 5 generalization to products of $n$ possibly
inhomogeneous binary symmetric channels (`BruenNewIdentities.tex`, `arXiv:2102.12692v1`).

## Main declarations

- `Papers.«arxiv-2102.12692».bscChannel`, `Papers.«arxiv-2102.12692».bscMatrix`,
  `Papers.«arxiv-2102.12692».bscSecondExtMatrix`,
  `Papers.«arxiv-2102.12692».productChannel`,
  `Papers.«arxiv-2102.12692».inhomogBscExtend`.
- `Papers.«arxiv-2102.12692».infoCapacity_productChannel`,
  `Papers.«arxiv-2102.12692».infoCapacity_dmcExtend`,
  `Papers.«arxiv-2102.12692».operationalAvgCapacity_dmcExtend`,
  `Papers.«arxiv-2102.12692».operationalMaxCapacity_dmcExtend`.
- `Papers.«arxiv-2102.12692».bscJointPMF`,
  `Papers.«arxiv-2102.12692».inhomogBscJointPMF`.
- `Papers.«arxiv-2102.12692».bsc_extension_entropies_and_capacity` (Theorem
  `\label{theorem:XYInputOutput}`),
  `Papers.«arxiv-2102.12692».bsc_two_example` (Section 2 Example),
  `Papers.«arxiv-2102.12692».inhomogBsc_extension_entropies_and_capacity` (Section 5
  generalization of Theorem `\label{theorem:XYInputOutput}`).

## Source correspondence

From `BruenNewIdentities.tex` (`arXiv:2102.12692v1`):
- Section 2 (lines 137–187) & Figure 1 (`\label{figure:nCopiesOfC}`): `bscChannel`, `bscMatrix`,
  `bscSecondExtMatrix`, `toReal_dmcExtend_two_bscChannel`.
- Theorem `\label{theorem:XYInputOutput}` (lines 189–205, 207–292):
  `bsc_extension_entropies_and_capacity`.
- Section 2 Example (lines 258–277): `bsc_two_example`.
- Section 5 (lines 670–677): `productChannel`, `inhomogBscExtend`,
  `inhomogBsc_extension_entropies_and_capacity`.

## Formalization notes

None in Section 2 or the Section 5 channel-product generalization.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_12692

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

private lemma log_two_pos' : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

section ProductChannelCapacity

/-- Independent $n$-fold product discrete channel $W_1 \times \cdots \times W_n$ over finite
coordinate alphabets. -/
@[expose] def productChannel {n : ℕ} {X Y : Fin n → Type*}
    (W : ∀ i, DiscreteChannel (X i) (Y i)) :
    DiscreteChannel (∀ i, X i) (∀ i, Y i) :=
  fun x ↦ PMF.pi fun i ↦ W i (x i)

/-- Definitional unfolding of `productChannel`. -/
lemma productChannel_def {n : ℕ} {X Y : Fin n → Type*}
    (W : ∀ i, DiscreteChannel (X i) (Y i)) :
    productChannel W = fun x ↦ PMF.pi fun i ↦ W i (x i) := rfl

/-- Pointwise evaluation of `productChannel W`. -/
@[simp, grind =]
theorem productChannel_apply {n : ℕ} {X Y : Fin n → Type*}
    (W : ∀ i, DiscreteChannel (X i) (Y i)) (x : ∀ i, X i) (y : ∀ i, Y i) :
    productChannel W x y = ∏ i : Fin n, W i (x i) (y i) := rfl

/-- Homogeneous `dmcExtend n W` is `productChannel (fun _ ↦ W)`. -/
theorem dmcExtend_eq_productChannel {X Y : Type*} (n : ℕ) (W : DiscreteChannel X Y) :
    dmcExtend n W = productChannel (fun _ : Fin n ↦ W) := rfl

private lemma map_eval_pi' {ι : Type*} [Fintype ι] {α : ι → Type*} (p : ∀ j, PMF (α j))
    (i : ι) : (PMF.pi p).map (fun y ↦ y i) = p i := by
  classical
  ext a
  rw [PMF.map_apply]
  let eqv : (α i × ∀ j : {j // j ≠ i}, α j.1) ≃ ∀ j : ι, α j := (Equiv.piSplitAt i α).symm
  rw [← eqv.tsum_eq, _root_.tsum_prod']
  have hprod : ∀ (b : α i) (g : ∀ j : {j // j ≠ i}, α j.1),
      PMF.pi p (eqv (b, g)) = p i b * PMF.pi (fun j : {j // j ≠ i} ↦ p j.1) g := fun b g ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : eqv (b, g) i = b := by simp [eqv]
    rw [hi]; congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {j : ι // j ≠ i} :=
      { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
        invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← esub.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : eqv (b, g) j.1 = g j := by simp [eqv, j.2]
    simpa [esub] using congrArg (p j.1) hj
  have hrow : ∀ b : α i,
      (∑' g : ∀ j : {j // j ≠ i}, α j.1,
        if a = eqv (b, g) i then PMF.pi p (eqv (b, g)) else 0) =
        if a = b then p i b else 0 := fun b ↦ by
    have hi : ∀ g, eqv (b, g) i = b := fun g ↦ by simp [eqv]
    simp_rw [hi, hprod b]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    · simp [hab]
  simp_rw [hrow]
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hb.symm]

private lemma sum_toReal_mul_comp' {α β : Type*} [Fintype α] [Fintype β] (q : PMF α)
    (f : α → β) (φ : β → ℝ) :
    (∑ a : α, (q a).toReal * φ (f a)) = ∑ b : β, (q.map f b).toReal * φ b := by
  classical
  have hmap : ∀ b : β, (q.map f b).toReal = ∑ a with f a = b, (q a).toReal := fun b ↦ by
    have heq : q.map f b = ∑ a with f a = b, q a := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by
        by_cases hfa : f a = b <;> [simp [hfa]; simp [hfa, Ne.symm hfa]]
    rw [heq, ENNReal.toReal_sum fun a _ ↦ q.apply_ne_top a]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun a _ ↦ Finset.mem_univ (f a))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hmap b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

/-- Conditional output entropy of `productChannel W` at input `x` is the sum of the
coordinate output entropies. -/
theorem pmfShannonEntropyReal_productChannel_apply {n : ℕ} {X Y : Fin n → Type*}
    [∀ i, Fintype (Y i)] (W : ∀ i, DiscreteChannel (X i) (Y i)) (x : ∀ i, X i) :
    pmfShannonEntropyReal (productChannel W x) =
      ∑ i : Fin n, pmfShannonEntropyReal (W i (x i)) := by
  rw [productChannel_def, pmfShannonEntropyReal_def,
    show (∑ y : ∀ i, Y i, Real.negMulLog (PMF.pi (fun i ↦ W i (x i)) y).toReal) =
      Real.log 2 * pmfEntropyBase 2 (PMF.pi fun i ↦ W i (x i)) by
      rw [pmfEntropyBase_def, Nat.cast_ofNat, mul_div_cancel₀ _ log_two_pos'.ne'],
    pmfEntropyBase_pi 2 (fun i : Fin n ↦ W i (x i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pmfEntropyBase_def, Nat.cast_ofNat, mul_div_cancel₀ _ log_two_pos'.ne',
    ← pmfShannonEntropyReal_def]

/-- Marginalizing the output of `productChannel W` onto coordinate `i` equals feeding the
$i$-th input marginal into `W i`. -/
theorem channelOutputPMF_productChannel_marginal {n : ℕ} {X Y : Fin n → Type*}
    (W : ∀ i, DiscreteChannel (X i) (Y i)) (q : PMF (∀ i, X i)) (i : Fin n) :
    (channelOutputPMF q (productChannel W)).map (fun y ↦ y i) =
      channelOutputPMF (q.map (fun x ↦ x i)) (W i) := by
  rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind, PMF.bind_map]
  congr 1; funext x
  rw [productChannel_def, map_eval_pi']; rfl

private lemma pmfShannonEntropyReal_le_sum_map_eval' {n : ℕ} {Y : Fin n → Type*}
    [∀ i, Fintype (Y i)] (r : PMF (∀ i, Y i)) :
    pmfShannonEntropyReal r ≤ ∑ i : Fin n, pmfShannonEntropyReal (r.map (fun y ↦ y i)) := by
  let rProd : PMF (∀ i, Y i) := PMF.pi fun i ↦ r.map (fun y ↦ y i)
  have hsub : r.support ⊆ rProd.support := fun y hy ↦ by
    rw [PMF.support_pi]
    exact fun i _ ↦ (PMF.mem_support_map_iff _ r (y i)).mpr ⟨y, hy, rfl⟩
  have hle := pmfShannonEntropy_le_pmfCrossEntropy r rProd
  rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, pmfCrossEntropy_fintype hsub] at hle
  have hrhs_eq : (∑ y : ∀ i, Y i, -(r y).toReal * Real.log (rProd y).toReal) =
      ∑ i : Fin n, pmfShannonEntropyReal (r.map (fun y ↦ y i)) := by
    have hterm : ∀ y : ∀ i, Y i, -(r y).toReal * Real.log (rProd y).toReal =
        ∑ i : Fin n, (r y).toReal * (-Real.log (r.map (fun z ↦ z i) (y i)).toReal) := fun y ↦ by
      by_cases hry : r y = 0
      · simp [hry]
      · have hi_pos : ∀ i : Fin n, (r.map (fun z ↦ z i) (y i)).toReal ≠ 0 := fun i ↦ by
          have hmem : y i ∈ (r.map (fun z ↦ z i)).support :=
            (PMF.mem_support_map_iff _ r (y i)).mpr ⟨y, (r.mem_support_iff y).mpr hry, rfl⟩
          exact (ENNReal.toReal_pos (((r.map _).mem_support_iff _).mp hmem)
            ((r.map _).apply_ne_top _)).ne'
        have hprod_y : (rProd y).toReal = ∏ i : Fin n, (r.map (fun z ↦ z i) (y i)).toReal := by
          change (PMF.pi (fun i ↦ r.map (fun z ↦ z i)) y).toReal = _
          rw [PMF.pi_apply, ENNReal.toReal_prod]
        rw [hprod_y, Real.log_prod fun i _ ↦ hi_pos i, neg_mul, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_toReal_mul_comp' r (fun z ↦ z i) (fun b ↦ -Real.log (r.map (fun z ↦ z i) b).toReal),
      pmfShannonEntropyReal_def]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Real.negMulLog_def]; ring
  rw [hrhs_eq] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun i _ ↦ pmfShannonEntropyReal_nonneg _)).mp hle

/-- Subadditivity of mutual information across an inhomogeneous product channel
`productChannel W`. -/
theorem channelMutualInfo_productChannel_le_sum {n : ℕ} {X Y : Fin n → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] (W : ∀ i, DiscreteChannel (X i) (Y i))
    (q : PMF (∀ i, X i)) :
    channelMutualInfo q (productChannel W) ≤
      ∑ i : Fin n, channelMutualInfo (q.map (fun x ↦ x i)) (W i) := by
  have hout := (pmfShannonEntropyReal_le_sum_map_eval'
    (channelOutputPMF q (productChannel W))).trans_eq <|
      Finset.sum_congr rfl fun i _ ↦ by rw [channelOutputPMF_productChannel_marginal]
  have hcond : (∑ x : ∀ i, X i, (q x).toReal * pmfShannonEntropyReal (productChannel W x)) =
      ∑ i : Fin n, ∑ x_i : X i, ((q.map (fun x ↦ x i)) x_i).toReal *
        pmfShannonEntropyReal (W i x_i) := by
    simp_rw [pmfShannonEntropyReal_productChannel_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦
      sum_toReal_mul_comp' q (fun x ↦ x i) (fun x_i ↦ pmfShannonEntropyReal (W i x_i))
  simp_rw [channelMutualInfo_def]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hcond]
  exact div_le_div_of_nonneg_right (by linarith) log_two_pos'.le

/-- Output distribution of `productChannel W` under a product input `PMF.pi p` is the product
of single-letter output distributions. -/
theorem channelOutputPMF_pi_productChannel {n : ℕ} {X Y : Fin n → Type*}
    [∀ i, Finite (X i)] (p : ∀ i, PMF (X i)) (W : ∀ i, DiscreteChannel (X i) (Y i)) :
    channelOutputPMF (PMF.pi p) (productChannel W) =
      PMF.pi fun i ↦ channelOutputPMF (p i) (W i) := by
  classical
  have _ : ∀ i, Fintype (X i) := fun i ↦ Fintype.ofFinite (X i)
  ext y
  rw [channelOutputPMF_apply_fintype, PMF.pi_apply]
  have hterm : ∀ x : ∀ i, X i, (PMF.pi p x * productChannel W x y) =
      ∏ i : Fin n, p i (x i) * W i (x i) (y i) := fun x ↦ by
    rw [PMF.pi_apply, productChannel_apply, Finset.prod_mul_distrib]
  simp_rw [hterm, ← Fintype.prod_sum fun i x_i ↦ p i x_i * W i x_i (y i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [channelOutputPMF_apply_fintype]

/-- Additivity of mutual information on product inputs for `productChannel W`. -/
theorem channelMutualInfo_pi_productChannel {n : ℕ} {X Y : Fin n → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] (p : ∀ i, PMF (X i))
    (W : ∀ i, DiscreteChannel (X i) (Y i)) :
    channelMutualInfo (PMF.pi p) (productChannel W) =
      ∑ i : Fin n, channelMutualInfo (p i) (W i) := by
  have hout : pmfShannonEntropyReal (channelOutputPMF (PMF.pi p) (productChannel W)) =
      ∑ i : Fin n, pmfShannonEntropyReal (channelOutputPMF (p i) (W i)) := by
    rw [channelOutputPMF_pi_productChannel,
      show pmfShannonEntropyReal (PMF.pi fun i ↦ channelOutputPMF (p i) (W i)) =
        Real.log 2 * pmfEntropyBase 2 (PMF.pi fun i ↦ channelOutputPMF (p i) (W i)) by
        rw [pmfShannonEntropyReal_def, pmfEntropyBase_def, Nat.cast_ofNat,
          mul_div_cancel₀ _ log_two_pos'.ne'],
      pmfEntropyBase_pi 2 (fun i ↦ channelOutputPMF (p i) (W i)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pmfEntropyBase_def, Nat.cast_ofNat, mul_div_cancel₀ _ log_two_pos'.ne',
      ← pmfShannonEntropyReal_def]
  have hcond : (∑ x : ∀ i, X i,
        (PMF.pi p x).toReal * pmfShannonEntropyReal (productChannel W x)) =
      ∑ i : Fin n, ∑ x_i : X i, (p i x_i).toReal * pmfShannonEntropyReal (W i x_i) := by
    simp_rw [pmfShannonEntropyReal_productChannel_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_toReal_mul_comp' (PMF.pi p) (fun x ↦ x i) (fun x_i ↦ pmfShannonEntropyReal (W i x_i)),
      map_eval_pi']
  simp_rw [channelMutualInfo_def]
  rw [hout, hcond, ← Finset.sum_sub_distrib, ← Finset.sum_div]

/-- Information capacity of an inhomogeneous product channel equals the sum of the component
capacities: $C(W_1 \times \cdots \times W_n) = \sum_{i=0}^{n-1} C(W_i)$. -/
theorem infoCapacity_productChannel {n : ℕ} {X Y : Fin n → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, Fintype (Y i)]
    (W : ∀ i, DiscreteChannel (X i) (Y i)) :
    infoCapacity (productChannel W) = ∑ i : Fin n, infoCapacity (W i) := by
  have hopt : ∀ i : Fin n, ∃ p : PMF (X i), channelMutualInfo p (W i) = infoCapacity (W i) :=
    fun i ↦ by
      obtain ⟨p, hp⟩ := optimalInputSet_nonempty (W i)
      exact ⟨p, mem_optimalInputSet_iff.mp hp⟩
  choose p hp using hopt
  refine le_antisymm ?_ ?_
  · rw [infoCapacity_def]
    refine csSup_le ⟨_, ⟨PMF.pi p, rfl⟩⟩ ?_
    rintro _ ⟨q, rfl⟩
    exact (channelMutualInfo_productChannel_le_sum W q).trans <|
      Finset.sum_le_sum fun i _ ↦ channelMutualInfo_le_infoCapacity _ (W i)
  · calc ∑ i : Fin n, infoCapacity (W i)
        = ∑ i : Fin n, channelMutualInfo (p i) (W i) := by simp_rw [hp]
      _ = channelMutualInfo (PMF.pi p) (productChannel W) :=
        (channelMutualInfo_pi_productChannel p W).symm
      _ ≤ infoCapacity (productChannel W) := channelMutualInfo_le_infoCapacity _ _

/-- Information capacity of `dmcExtend n W` equals `n * infoCapacity W`. -/
theorem infoCapacity_dmcExtend {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (n : ℕ) (W : DiscreteChannel X Y) :
    infoCapacity (dmcExtend n W) = (n : ℝ) * infoCapacity W := by
  rw [dmcExtend_eq_productChannel, infoCapacity_productChannel, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Average-error operational capacity of `dmcExtend n W` equals `n * infoCapacity W`. -/
theorem operationalAvgCapacity_dmcExtend {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (n : ℕ) (W : DiscreteChannel X Y) :
    operationalAvgCapacity (dmcExtend n W) = (n : ℝ) * infoCapacity W := by
  rw [operationalAvgCapacity_eq_infoCapacity, infoCapacity_dmcExtend]

/-- Maximum-error operational capacity of `dmcExtend n W` equals `n * infoCapacity W`. -/
theorem operationalMaxCapacity_dmcExtend {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (n : ℕ) (W : DiscreteChannel X Y) :
    operationalMaxCapacity (dmcExtend n W) = (n : ℝ) * infoCapacity W := by
  rw [operationalMaxCapacity_eq_infoCapacity, infoCapacity_dmcExtend]

end ProductChannelCapacity

section BinarySymmetricChannelAndExtensions

/-- Bruen's binary symmetric channel with success probability $p \in [0, 1]$ and error
probability $q = 1 - p$, defined on the canonical `binarySymmetricChannel` carrier. -/
@[expose] def bscChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : DiscreteChannel Bool Bool :=
  binarySymmetricChannel (1 - p) (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)

/-- Definitional unfolding of `bscChannel`. -/
lemma bscChannel_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bscChannel p hp0 hp1 =
      binarySymmetricChannel (1 - p) (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) := rfl

/-- Real-valued transition probability of `bscChannel p hp0 hp1`. -/
@[simp, grind =]
theorem toReal_bscChannel_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Bool) :
    (bscChannel p hp0 hp1 x y).toReal = if y = x then p else 1 - p := by
  rw [bscChannel_def, toReal_binarySymmetricChannel_apply]
  split_ifs <;> ring

/-- Section 2 channel matrix $P = \begin{pmatrix} p & q \\ q & p \end{pmatrix}$ (`q = 1 - p`)
of `bscChannel p hp0 hp1`. -/
@[expose] def bscMatrix (p : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun x y ↦ if y = x then p else 1 - p

/-- Definitional unfolding of `bscMatrix`. -/
lemma bscMatrix_def (p : ℝ) :
    bscMatrix p = Matrix.of fun x y ↦ if y = x then p else 1 - p := rfl

/-- Entrywise evaluation of `bscMatrix p`. -/
@[simp]
theorem bscMatrix_apply (p : ℝ) (x y : Bool) :
    bscMatrix p x y = if y = x then p else 1 - p := rfl

/-- `bscMatrix p` agrees entrywise with `(bscChannel p hp0 hp1 x y).toReal`. -/
theorem toReal_bscChannel_eq_bscMatrix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Bool) :
    (bscChannel p hp0 hp1 x y).toReal = bscMatrix p x y :=
  toReal_bscChannel_apply p hp0 hp1 x y

/-- Section 2 second extension channel matrix $P^{(2)}$ on `Bool × Bool`, satisfying the block
Kronecker structure $\begin{pmatrix} p P & q P \\ q P & p P \end{pmatrix}$. -/
@[expose] def bscSecondExtMatrix (p : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  Matrix.of fun x y ↦ bscMatrix p x.1 y.1 * bscMatrix p x.2 y.2

/-- Definitional unfolding of `bscSecondExtMatrix`. -/
lemma bscSecondExtMatrix_def (p : ℝ) :
    bscSecondExtMatrix p = Matrix.of fun x y ↦ bscMatrix p x.1 y.1 * bscMatrix p x.2 y.2 := rfl

/-- Block form of $P^{(2)}$: `bscSecondExtMatrix p (x₁, x₂) (y₁, y₂) = P x₁ y₁ * P x₂ y₂`,
matching $\begin{pmatrix} p P & q P \\ q P & p P \end{pmatrix}$ in Section 2. -/
theorem bscSecondExtMatrix_apply_block (p : ℝ) (x₁ x₂ y₁ y₂ : Bool) :
    bscSecondExtMatrix p (x₁, x₂) (y₁, y₂) =
      (if y₁ = x₁ then p else 1 - p) * bscMatrix p x₂ y₂ := rfl

/-- Transition probabilities of `dmcExtend 2 (bscChannel p hp0 hp1)` agree entrywise with
`bscSecondExtMatrix p`. -/
theorem toReal_dmcExtend_two_bscChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Fin 2 → Bool) :
    (dmcExtend 2 (bscChannel p hp0 hp1) x y).toReal =
      bscSecondExtMatrix p (x 0, x 1) (y 0, y 1) := by
  rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod, Fin.prod_univ_two,
    toReal_bscChannel_apply, toReal_bscChannel_apply]
  rfl

/-- Product of $n$ possibly inhomogeneous binary symmetric channels with coordinate success
probabilities `p i ∈ [0, 1]` (Section 5, lines 672–676). -/
@[expose] def inhomogBscExtend {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    DiscreteChannel (Fin n → Bool) (Fin n → Bool) :=
  productChannel fun i ↦ bscChannel (p i) (hp i).1 (hp i).2

/-- Definitional unfolding of `inhomogBscExtend`. -/
lemma inhomogBscExtend_def {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    inhomogBscExtend p hp = productChannel fun i ↦ bscChannel (p i) (hp i).1 (hp i).2 := rfl

/-- Constant success probability specializes `inhomogBscExtend` to `dmcExtend n`. -/
theorem inhomogBscExtend_const (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    inhomogBscExtend (fun _ : Fin n ↦ p) (fun _ ↦ ⟨hp0, hp1⟩) =
      dmcExtend n (bscChannel p hp0 hp1) := rfl

/-- Joint input-output PMF on `(Fin n → Bool) × (Fin n → Bool)` for `inhomogBscExtend p hp`
under uniform i.i.d. input on `{0, 1}^n`. -/
@[expose] def inhomogBscJointPMF {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    PMF ((Fin n → Bool) × (Fin n → Bool)) :=
  channelJointPMF (PMF.uniformFintype (Fin n → Bool)) (inhomogBscExtend p hp)

/-- Definitional unfolding of `inhomogBscJointPMF`. -/
lemma inhomogBscJointPMF_def {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    inhomogBscJointPMF p hp =
      channelJointPMF (PMF.uniformFintype (Fin n → Bool)) (inhomogBscExtend p hp) := rfl

/-- Joint input-output PMF on `(Fin n → Bool) × (Fin n → Bool)` for `dmcExtend n` of
`bscChannel p hp0 hp1` under uniform i.i.d. input on `{0, 1}^n`. -/
@[expose] def bscJointPMF (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF ((Fin n → Bool) × (Fin n → Bool)) :=
  channelJointPMF (PMF.uniformFintype (Fin n → Bool)) (dmcExtend n (bscChannel p hp0 hp1))

/-- Definitional unfolding of `bscJointPMF`. -/
lemma bscJointPMF_def (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bscJointPMF n p hp0 hp1 =
      channelJointPMF (PMF.uniformFintype (Fin n → Bool)) (dmcExtend n (bscChannel p hp0 hp1)) :=
  rfl

/-- `bscJointPMF n p hp0 hp1` is the constant-parameter specialization of `inhomogBscJointPMF`. -/
theorem bscJointPMF_eq_inhomogBscJointPMF (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bscJointPMF n p hp0 hp1 = inhomogBscJointPMF (fun _ : Fin n ↦ p) (fun _ ↦ ⟨hp0, hp1⟩) :=
  rfl

private lemma uniformFintype_fin_bool_eq_pi (n : ℕ) :
    PMF.uniformFintype (Fin n → Bool) = PMF.pi fun _ : Fin n ↦ PMF.uniformFintype Bool := by
  ext x
  rw [PMF.uniformFintype_apply, PMF.pi_apply]
  simp [PMF.uniformFintype_apply, ← ENNReal.inv_pow]

private lemma channelOutputPMF_uniform_bscChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    channelOutputPMF (PMF.uniformFintype Bool) (bscChannel p hp0 hp1) =
      PMF.uniformFintype Bool := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF _ _).apply_ne_top y)
    ((PMF.uniformFintype Bool).apply_ne_top y)).mp
  rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
  simp only [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    toReal_bscChannel_apply]
  cases y <;> simp <;> ring

private lemma inhomogBsc_fst_entropy {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    shannonEntropyRVBits Prod.fst (inhomogBscJointPMF p hp).toMeasure = (n : ℝ) := by
  rw [shannonEntropyRVBits_toMeasure _ measurable_fst, inhomogBscJointPMF_def,
    map_fst_channelJointPMF, uniformFintype_fin_bool_eq_pi, pmfEntropyBase_pi]
  simp only [pmfEntropyBase_two_bool, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [← one_div, Real.qaryEntropyBase_two_half]
  simp

private lemma inhomogBsc_snd_entropy {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    shannonEntropyRVBits Prod.snd (inhomogBscJointPMF p hp).toMeasure = (n : ℝ) := by
  rw [shannonEntropyRVBits_toMeasure _ measurable_snd, inhomogBscJointPMF_def,
    map_snd_channelJointPMF, uniformFintype_fin_bool_eq_pi, inhomogBscExtend_def,
    channelOutputPMF_pi_productChannel]
  simp_rw [channelOutputPMF_uniform_bscChannel]
  rw [pmfEntropyBase_pi]
  simp only [pmfEntropyBase_two_bool, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [← one_div, Real.qaryEntropyBase_two_half]
  simp

private lemma condEntropyRVBits_snd_fst_inhomogBsc {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    condEntropyRVBits Prod.snd Prod.fst (inhomogBscJointPMF p hp).toMeasure =
      ∑ i : Fin n, Real.qaryEntropyBase 2 (p i) := by
  let J := inhomogBscJointPMF p hp
  let P := J.toMeasure
  have hfst : ∀ x : Fin n → Bool, P.real (Prod.fst ⁻¹' {x}) = (PMF.uniformFintype _ x).toReal :=
    fun x ↦ by
      have hmap : P.fst = (J.map Prod.fst).toMeasure := by
        rw [Measure.fst, PMF.toMeasure_map Prod.fst J measurable_fst]
      rw [Measure.real, ← Measure.fst_apply (measurableSet_singleton x), hmap,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        show J = channelJointPMF (PMF.uniformFintype (Fin n → Bool)) (inhomogBscExtend p hp) from
          inhomogBscJointPMF_def p hp,
        map_fst_channelJointPMF]
  have hsnd_fst : ∀ (x y : Fin n → Bool),
      P.real (Prod.snd ⁻¹' {y} ∩ Prod.fst ⁻¹' {x}) =
        (PMF.uniformFintype (Fin n → Bool) x).toReal *
          (inhomogBscExtend p hp x y).toReal := fun x y ↦ by
    have hev : Prod.snd ⁻¹' {y} ∩ Prod.fst ⁻¹' {x} =
        ({(x, y)} : Set ((Fin n → Bool) × (Fin n → Bool))) := by
      ext ⟨a, b⟩; simp [and_comm]
    rw [hev, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      show J = channelJointPMF (PMF.uniformFintype (Fin n → Bool)) (inhomogBscExtend p hp) from
        inhomogBscJointPMF_def p hp,
      channelJointPMF_apply, ENNReal.toReal_mul]
  rw [condEntropyRVBits_eq_weighted_sum measurable_snd.aemeasurable measurable_fst.aemeasurable]
  have hinner : ∀ x : Fin n → Bool,
      (if P.real (Prod.fst ⁻¹' {x}) = 0 then 0 else P.real (Prod.fst ⁻¹' {x}) *
        ∑ y : Fin n → Bool,
          -(P.real (Prod.snd ⁻¹' {y} ∩ Prod.fst ⁻¹' {x}) / P.real (Prod.fst ⁻¹' {x})) *
            Real.logb 2 (P.real (Prod.snd ⁻¹' {y} ∩ Prod.fst ⁻¹' {x}) /
              P.real (Prod.fst ⁻¹' {x}))) =
        (PMF.uniformFintype (Fin n → Bool) x).toReal *
          ∑ i : Fin n, Real.qaryEntropyBase 2 (p i) := fun x ↦ by
    have hpx_ne : (PMF.uniformFintype (Fin n → Bool) x).toReal ≠ 0 := by
      rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      positivity
    simp only [hfst x, hpx_ne, ↓reduceIte]
    congr 1
    have hdiv : ∀ y : Fin n → Bool,
        P.real (Prod.snd ⁻¹' {y} ∩ Prod.fst ⁻¹' {x}) /
          (PMF.uniformFintype (Fin n → Bool) x).toReal =
          (inhomogBscExtend p hp x y).toReal := fun y ↦ by
      rw [hsnd_fst, mul_div_cancel_left₀ _ hpx_ne]
    simp_rw [hdiv]
    rw [← vecEntropyBits_eq_sum_neg_mul_logb, vecEntropyBits_pmf,
      show pmfEntropyBase 2 (inhomogBscExtend p hp x) =
        pmfShannonEntropyReal (inhomogBscExtend p hp x) / Real.log 2 by
        rw [pmfEntropyBase_def, pmfShannonEntropyReal_def, Nat.cast_ofNat],
      inhomogBscExtend_def, pmfShannonEntropyReal_productChannel_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bscChannel_def, pmfShannonEntropyReal_binarySymmetricChannel_apply,
      mul_div_cancel_left₀ _ log_two_pos'.ne', qaryEntropyBase_two_one_sub]
  rw [Finset.sum_congr rfl fun x _ ↦ hinner x, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Section 5 generalization of Theorem `\label{theorem:XYInputOutput}` (lines 672–676): for the
product of $n$ possibly inhomogeneous binary symmetric channels with success probabilities
$p_i \in [0, 1]$ and uniform input $\mathbf{X} \in \{0, 1\}^n$:
(a) $H(\mathbf{X}) = n$,
(b) $H(\mathbf{Y}) = n$,
(c) $H(\mathbf{X} \mid \mathbf{Y}) = \sum_{i=0}^{n-1} h(p_i)$,
(d) the information capacity of the product channel is $\sum_{i=0}^{n-1} (1 - h(p_i))$. -/
theorem inhomogBsc_extension_entropies_and_capacity {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    let P := (inhomogBscJointPMF p hp).toMeasure
    shannonEntropyRVBits Prod.fst P = (n : ℝ) ∧
    shannonEntropyRVBits Prod.snd P = (n : ℝ) ∧
    condEntropyRVBits Prod.fst Prod.snd P = ∑ i : Fin n, Real.qaryEntropyBase 2 (p i) ∧
    infoCapacity (inhomogBscExtend p hp) = ∑ i : Fin n, (1 - Real.qaryEntropyBase 2 (p i)) := by
  intro P
  have hx := inhomogBsc_fst_entropy p hp
  have hy := inhomogBsc_snd_entropy p hp
  have hsymm := shannonEntropyRVBits_add_condEntropyRVBits_symm (P := P)
    measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hxy : condEntropyRVBits Prod.fst Prod.snd P =
      condEntropyRVBits Prod.snd Prod.fst P := by linarith
  have hcap : infoCapacity (inhomogBscExtend p hp) =
      ∑ i : Fin n, (1 - Real.qaryEntropyBase 2 (p i)) := by
    rw [inhomogBscExtend_def, infoCapacity_productChannel]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bscChannel_def, infoCapacity_binarySymmetricChannel, qaryEntropyBase_two_one_sub]
  exact ⟨hx, hy, hxy.trans (condEntropyRVBits_snd_fst_inhomogBsc p hp), hcap⟩

/-- Theorem `\label{theorem:XYInputOutput}` (Section 2, lines 189–205): for the $n$-th
extension $C^{(n)}$ of a binary symmetric channel with success probability $p \in [0, 1]$
and uniform input $\mathbf{X} \in \{0, 1\}^n$:
(a) $H(\mathbf{X}) = n$,
(b) $H(\mathbf{Y}) = n$,
(c) $H(\mathbf{X} \mid \mathbf{Y}) = n\, H(p, q)$,
(d) the capacity of $C^{(n)}$ is $n\,(1 - H(p, q))$ (for information, average-error
    operational, and maximum-error operational capacity). -/
theorem bsc_extension_entropies_and_capacity (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let W := dmcExtend n (bscChannel p hp0 hp1)
    let P := (bscJointPMF n p hp0 hp1).toMeasure
    shannonEntropyRVBits Prod.fst P = (n : ℝ) ∧
    shannonEntropyRVBits Prod.snd P = (n : ℝ) ∧
    condEntropyRVBits Prod.fst Prod.snd P = (n : ℝ) * Real.qaryEntropyBase 2 p ∧
    infoCapacity W = (n : ℝ) * (1 - Real.qaryEntropyBase 2 p) ∧
    operationalAvgCapacity W = (n : ℝ) * (1 - Real.qaryEntropyBase 2 p) ∧
    operationalMaxCapacity W = (n : ℝ) * (1 - Real.qaryEntropyBase 2 p) := by
  have h := inhomogBsc_extension_entropies_and_capacity (n := n) (fun _ ↦ p)
    (fun _ ↦ ⟨hp0, hp1⟩)
  rcases h with ⟨hx, hy, hxy, hcap⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hxy hcap
  have hcap' : infoCapacity (dmcExtend n (bscChannel p hp0 hp1)) =
      (n : ℝ) * (1 - Real.qaryEntropyBase 2 p) := by
    rw [← inhomogBscExtend_const n p hp0 hp1, hcap]
  refine ⟨hx, hy, hxy, hcap', ?_, ?_⟩
  · rw [operationalAvgCapacity_eq_infoCapacity, hcap']
  · rw [operationalMaxCapacity_eq_infoCapacity, hcap']

/-- Section 2 Example (lines 258–277): for $n = 2$ and input $\mathbf{x}_0 = (0, 1)$,
the input marginal probability is $1/4$ and the conditional output entropy
$-(q^2 \log_2 q^2 + p^2 \log_2 p^2 + qp \log_2(qp) + pq \log_2(pq))$ simplifies to
$2 H(p, q)$. -/
theorem bsc_two_example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := 1 - p
    let x₀ : Fin 2 → Bool := ![false, true]
    let P := (bscJointPMF 2 p hp0 hp1).toMeasure
    P.real (Prod.fst ⁻¹' {x₀}) = 1 / 4 ∧
    pmfEntropyBase 2 (dmcExtend 2 (bscChannel p hp0 hp1) x₀) = 2 * Real.qaryEntropyBase 2 p ∧
    vecEntropyBits ![q ^ 2, p ^ 2, q * p, p * q] = 2 * Real.qaryEntropyBase 2 p := by
  intro q x₀ P
  have hprob : P.real (Prod.fst ⁻¹' {x₀}) = 1 / 4 := by
    have hmap : P.fst = ((bscJointPMF 2 p hp0 hp1).map Prod.fst).toMeasure := by
      rw [Measure.fst, PMF.toMeasure_map Prod.fst _ measurable_fst]
    rw [Measure.real, ← Measure.fst_apply (measurableSet_singleton x₀), hmap,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x₀), bscJointPMF_def,
      map_fst_channelJointPMF, PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    norm_num
  have hent : pmfEntropyBase 2 (dmcExtend 2 (bscChannel p hp0 hp1) x₀) =
      2 * Real.qaryEntropyBase 2 p := by
    rw [dmcExtend_eq_productChannel,
      show pmfEntropyBase 2 (productChannel (fun _ : Fin 2 ↦ bscChannel p hp0 hp1) x₀) =
        pmfShannonEntropyReal (productChannel (fun _ : Fin 2 ↦ bscChannel p hp0 hp1) x₀) /
          Real.log 2 by rw [pmfEntropyBase_def, pmfShannonEntropyReal_def, Nat.cast_ofNat],
      pmfShannonEntropyReal_productChannel_apply]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, bscChannel_def,
      pmfShannonEntropyReal_binarySymmetricChannel_apply, Nat.cast_ofNat, mul_div_assoc,
      mul_div_cancel_left₀ _ log_two_pos'.ne', qaryEntropyBase_two_one_sub]
  have hvec : vecEntropyBits ![q ^ 2, p ^ 2, q * p, p * q] = 2 * Real.qaryEntropyBase 2 p := by
    rw [vecEntropyBits_def, Fin.sum_univ_four]
    have hv0 : (![q ^ 2, p ^ 2, q * p, p * q] : Fin 4 → ℝ) 0 = q ^ 2 := rfl
    have hv1 : (![q ^ 2, p ^ 2, q * p, p * q] : Fin 4 → ℝ) 1 = p ^ 2 := rfl
    have hv2 : (![q ^ 2, p ^ 2, q * p, p * q] : Fin 4 → ℝ) 2 = q * p := rfl
    have hv3 : (![q ^ 2, p ^ 2, q * p, p * q] : Fin 4 → ℝ) 3 = p * q := rfl
    rw [hv0, hv1, hv2, hv3, sq, sq, Real.negMulLog_mul, Real.negMulLog_mul, Real.negMulLog_mul,
      Real.negMulLog_mul, Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hpq : p + q = 1 := by simp [q]
    have hid : q * Real.negMulLog q + q * Real.negMulLog q +
        (p * Real.negMulLog p + p * Real.negMulLog p) +
        (p * Real.negMulLog q + q * Real.negMulLog p) +
        (q * Real.negMulLog p + p * Real.negMulLog q) =
        2 * (Real.negMulLog p + Real.negMulLog q) := by
      calc q * Real.negMulLog q + q * Real.negMulLog q +
            (p * Real.negMulLog p + p * Real.negMulLog p) +
            (p * Real.negMulLog q + q * Real.negMulLog p) +
            (q * Real.negMulLog p + p * Real.negMulLog q)
          = 2 * (p + q) * Real.negMulLog p + 2 * (p + q) * Real.negMulLog q := by ring
        _ = 2 * (Real.negMulLog p + Real.negMulLog q) := by rw [hpq]; ring
    rw [hid]
    simp only [q]
    ring
  exact ⟨hprob, hent, hvec⟩

end BinarySymmetricChannelAndExtensions

end Papers.arxiv_2102_12692

end
