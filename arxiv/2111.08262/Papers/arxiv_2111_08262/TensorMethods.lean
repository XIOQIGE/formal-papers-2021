module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PolynomialMethod.MultilinearRank
public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import PaperLib.LinearAlgebra.PiTensorProduct.Subrank
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2111_08262.CornerDefs

import PaperLib.Analysis.Subadditive.PositiveFekete
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tensor Methods and Slice Rank

This module formalizes Section 3.1 of Christandl, Fawzi, Ta, and Zuiddam (`arXiv:2111.08262v1`):
coordinate `k`-tensors bridged to indexed tensor products `⨂[K] i : Fin k, (I i → K)`, tensor
Kronecker products and powers, Strassen's restriction preorder, Example 28, tensor subrank, tensor
rank, asymptotic subrank, and `k`-fold slice rank and asymptotic slice rank (with
`subrank ≤ sliceRank` and `\tilde{Q} ≤ \tilde{\mathrm{SR}}`). Section 3.2 and Table 1 continue
in `Papers.«arxiv-2111.08262».InducedMatchings`.

## Main declarations

* `Papers.«arxiv-2111.08262».unitArray`, `Papers.«arxiv-2111.08262».tensorKroneckerProd`,
  `Papers.«arxiv-2111.08262».tensorPow`: unit `k`-tensors `\langle r \rangle`, Kronecker products,
  and `n`-fold tensor powers, bridged to `DirectedHypergraph.strongProd` and `strongPow`.
* `Papers.«arxiv-2111.08262».CoordRestrictsTo`,
  `Papers.«arxiv-2111.08262».coordRestrictsTo_example28`: Strassen restriction on coordinate
  `k`-tensors (bridged to `PiTensorProduct.RestrictsTo` and standard-basis linear maps/matrices)
  and Example 28.
* `Papers.«arxiv-2111.08262».arraySubrank`, `Papers.«arxiv-2111.08262».arrayRank`,
  `Papers.«arxiv-2111.08262».asympSubrank`,
  `Papers.«arxiv-2111.08262».tendsto_arraySubrank_tensorPow_rpow`: subrank, rank, `k = 2` matrix
  rank agreement, `k = 3` strict gap, supermultiplicativity, and Fekete's limit.
* `Papers.«arxiv-2111.08262».IsSliceRankOne`, `Papers.«arxiv-2111.08262».HasKSliceRankLe`,
  `Papers.«arxiv-2111.08262».kSliceRank`, `Papers.«arxiv-2111.08262».asympSliceRank`,
  `Papers.«arxiv-2111.08262».arraySubrank_le_kSliceRank`,
  `Papers.«arxiv-2111.08262».asympSubrank_le_asympSliceRank`: general `k`-fold slice rank and
  asymptotic slice rank, bridged to `sliceRank` at `k = 3`, with Tao's diagonal lower bound and
  asymptotic comparison.

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 1.2 (L527-538) and Section 3.1 (L1756-1839):
  `unitArray`, `tensorKroneckerProd`, `tensorPow`, `CoordRestrictsTo`, `example28Source`,
  `example28Target`, `coordRestrictsTo_example28`, `arraySubrank`, `arrayRank`, `asympSubrank`,
  `kSliceRank`, `asympSliceRank`, `arraySubrank_le_kSliceRank`, `asympSubrank_le_asympSliceRank`.

-/

public section

namespace Papers.arxiv_2111_08262

open Filter Topology
open scoped TensorProduct

/-! ### Supermultiplicative sequence Fekete helper -/

private lemma nat_rpow_one_div_le_of_le_pow {a B n : ℕ} (hn : 1 ≤ n) (hle : a ≤ B ^ n) :
    (a : ℝ) ^ (1 / (n : ℝ)) ≤ (B : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle' : (a : ℝ) ≤ (B : ℝ) ^ n := by exact_mod_cast hle
  calc
    (a : ℝ) ^ (1 / (n : ℝ)) ≤ ((B : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hle' (by positivity)
    _ = (B : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel hn0.ne', Real.rpow_one]

lemma tendsto_rpow_iSup_of_supermul {q : ℕ → ℕ} {B : ℕ}
    (hq0 : q 1 = 0 → ∀ n : ℕ, 1 ≤ n → q n = 0)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → q m * q n ≤ q (m + n))
    (hbdd : ∀ n : ℕ, 1 ≤ n → q n ≤ B ^ n) :
    Tendsto (fun n : ℕ ↦ (q n : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (⨆ n : {n : ℕ // 1 ≤ n}, (q n.1 : ℝ) ^ (1 / (n.1 : ℝ)))) := by
  have hB_bdd : BddAbove (Set.range fun n : {n : ℕ // 1 ≤ n} ↦
      (q n.1 : ℝ) ^ (1 / (n.1 : ℝ))) :=
    ⟨(B : ℝ), by rintro _ ⟨⟨n, hn⟩, rfl⟩; exact nat_rpow_one_div_le_of_le_pow hn (hbdd n hn)⟩
  by_cases hz : q 1 = 0
  · have hsup0 : (⨆ n : {n : ℕ // 1 ≤ n}, (q n.1 : ℝ) ^ (1 / (n.1 : ℝ))) = 0 := by
      have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
      refine le_antisymm (ciSup_le fun ⟨n, hn⟩ ↦ ?_)
        (Real.iSup_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      rw [hq0 hz n hn, Nat.cast_zero,
        Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)))]
    rw [hsup0]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only
    rw [hq0 hz n hn, Nat.cast_zero,
      Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)))]
  · have hpos1 : 1 ≤ q 1 := Nat.one_le_iff_ne_zero.mpr hz
    have hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ q n := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => exact hpos1
      | succ m hm ih => exact (Nat.mul_le_mul ih hpos1).trans (hmul m 1 hm le_rfl)
    let a : ℕ → ℝ := fun n ↦ -Real.log (q n : ℝ)
    have ha_sub : Subadditive.PosSubadditive a := by
      rw [Subadditive.posSubadditive_iff]
      intro m n hm hn
      have hm0 : (0 : ℝ) < (q m : ℝ) := Nat.cast_pos.mpr (hpos m hm)
      have hn0 : (0 : ℝ) < (q n : ℝ) := Nat.cast_pos.mpr (hpos n hn)
      have hmn : (q m : ℝ) * (q n : ℝ) ≤ (q (m + n) : ℝ) := by exact_mod_cast hmul m n hm hn
      have hlog := Real.log_le_log (mul_pos hm0 hn0) hmn
      rw [Real.log_mul hm0.ne' hn0.ne'] at hlog
      dsimp only [a]; linarith
    have ha_bdd : ∀ n : ℕ, 1 ≤ n → -Real.log (B : ℝ) * (n : ℝ) ≤ a n ∧ a n ≤ 0 * (n : ℝ) :=
      fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (q n : ℝ) := Nat.cast_pos.mpr (hpos n hn)
      have hle : (q n : ℝ) ≤ (B : ℝ) ^ n := by exact_mod_cast hbdd n hn
      have hlog1 := Real.log_le_log hn_pos hle
      rw [Real.log_pow] at hlog1
      have hlog2 := Real.log_nonneg (Nat.one_le_cast.mpr (hpos n hn))
      dsimp only [a]; constructor <;> linarith
    obtain ⟨L, -, hL_tendsto⟩ := Subadditive.tendsto_div_of_pos_of_bdd ha_sub ha_bdd
    have hexp_tendsto :
        Tendsto (fun n : ℕ ↦ Real.exp (-a n / (n : ℝ))) atTop (𝓝 (Real.exp (-L))) :=
      (Real.continuous_exp.tendsto (-L)).comp (by simpa only [neg_div] using hL_tendsto.neg)
    have hcongr : (fun n : ℕ ↦ Real.exp (-a n / (n : ℝ))) =ᶠ[atTop]
        (fun n : ℕ ↦ (q n : ℝ) ^ (1 / (n : ℝ))) :=
      (eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn_pos : (0 : ℝ) < (q n : ℝ) := Nat.cast_pos.mpr (hpos n hn)
        dsimp only [a]; rw [neg_neg, Real.rpow_def_of_pos hn_pos, div_eq_mul_one_div]
    have hrpow_tendsto := hexp_tendsto.congr' hcongr
    have hL_eq : Real.exp (-L) = ⨆ n : {n : ℕ // 1 ≤ n}, (q n.1 : ℝ) ^ (1 / (n.1 : ℝ)) := by
      refine le_antisymm (le_of_tendsto hrpow_tendsto
          ((eventually_ge_atTop 1).mono fun n hn ↦ le_ciSup hB_bdd ⟨n, hn⟩)) ?_
      have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
      refine ciSup_le fun ⟨n, hn⟩ ↦ ?_
      have hsubseq : Tendsto (fun m : ℕ ↦ a (m * n) / ((m * n : ℕ) : ℝ)) atTop (𝓝 L) :=
        hL_tendsto.comp (tendsto_id.atTop_mul_const' (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
      have hL_le : L ≤ a n / (n : ℝ) := by
        refine le_of_tendsto hsubseq ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [Nat.cast_mul, div_le_iff₀ (mul_pos hm_pos hn_pos)]
        calc
          a (m * n) ≤ (m : ℝ) * a n := ha_sub.apply_mul_le hm hn
          _ = a n / (n : ℝ) * ((m : ℝ) * (n : ℝ)) := by field_simp
      have hn_pos : (0 : ℝ) < (q n : ℝ) := Nat.cast_pos.mpr (hpos n hn)
      have h_eq : (q n : ℝ) ^ (1 / (n : ℝ)) = Real.exp (-a n / (n : ℝ)) := by
        rw [Real.rpow_def_of_pos hn_pos]; congr 1; dsimp only [a]; ring
      exact h_eq ▸ Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    exact hL_eq ▸ hrpow_tendsto

/-! ### Coordinate `k`-tensors, unit tensors, Kronecker products, and tensor powers -/

/-- The coordinate unit `k`-tensor `\langle r \rangle` of size `r`, equal to `1` on constant
diagonal tuples `(a, ..., a)` (`a : Fin r`) and `0` elsewhere (L1779, L1804). -/
noncomputable def unitArray (K : Type*) [Zero K] [One K] (k r : ℕ) (x : Fin k → Fin r) : K := by
  classical exact if ∃ a : Fin r, x = fun _ ↦ a then 1 else 0

lemma unitArray_def (K : Type*) [Zero K] [One K] (k r : ℕ) (x : Fin k → Fin r) :
    unitArray K k r x = by classical exact if ∃ a : Fin r, x = fun _ ↦ a then 1 else 0 := by
  rfl

@[simp]
lemma unitArray_const (K : Type*) [Zero K] [One K] (k : ℕ) {r : ℕ} (a : Fin r) :
    unitArray K k r (fun _ ↦ a) = 1 := by
  classical
  have hex : ∃ b : Fin r, (fun _ : Fin k ↦ a) = fun _ ↦ b := ⟨a, rfl⟩
  simp [unitArray, hex]

lemma unitArray_of_not_const (K : Type*) [Zero K] [One K] {k r : ℕ} {x : Fin k → Fin r}
    (hx : ¬ ∃ a : Fin r, x = fun _ ↦ a) : unitArray K k r x = 0 := by
  classical simp [unitArray, hx]

/-- Under `PiTensorProduct.piFunEquiv`, `PiTensorProduct.diagTensor K (Fin k) r` corresponds to
`unitArray K k r` whenever `1 ≤ k`. -/
theorem piFunEquiv_diagTensor_eq_unitArray (K : Type*) [CommSemiring K] {k : ℕ} (hk : 1 ≤ k)
    (r : ℕ) :
    PiTensorProduct.piFunEquiv (R := K) (fun _ : Fin k ↦ Fin r)
      (PiTensorProduct.diagTensor K (Fin k) r) = unitArray K k r := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  ext x
  rw [PiTensorProduct.piFunEquiv_diagTensor_apply, unitArray_def]

/-- Inverse bridge sending `unitArray K k r` to `PiTensorProduct.diagTensor K (Fin k) r`. -/
theorem piFunEquiv_symm_unitArray (K : Type*) [CommSemiring K] {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (PiTensorProduct.piFunEquiv (R := K) (fun _ : Fin k ↦ Fin r)).symm (unitArray K k r) =
      PiTensorProduct.diagTensor K (Fin k) r := by
  rw [← piFunEquiv_diagTensor_eq_unitArray K hk r, LinearEquiv.symm_apply_apply]

/-- Tensor Kronecker product `f \otimes f'` of two coordinate `k`-tensors (L1774). -/
def tensorKroneckerProd {K : Type*} [Mul K] {k : ℕ} {I₁ I₂ : Fin k → Type*}
    (f : (∀ i, I₁ i) → K) (f' : (∀ i, I₂ i) → K) (x : ∀ i : Fin k, I₁ i × I₂ i) : K :=
  f (fun i ↦ (x i).1) * f' (fun i ↦ (x i).2)

lemma tensorKroneckerProd_def {K : Type*} [Mul K] {k : ℕ} {I₁ I₂ : Fin k → Type*}
    (f : (∀ i, I₁ i) → K) (f' : (∀ i, I₂ i) → K) (x : ∀ i : Fin k, I₁ i × I₂ i) :
    tensorKroneckerProd f f' x = f (fun i ↦ (x i).1) * f' (fun i ↦ (x i).2) := by
  rfl

@[simp]
lemma tensorKroneckerProd_apply {K : Type*} [Mul K] {k : ℕ} {I₁ I₂ : Fin k → Type*}
    (f : (∀ i, I₁ i) → K) (f' : (∀ i, I₂ i) → K) (x : ∀ i : Fin k, I₁ i × I₂ i) :
    tensorKroneckerProd f f' x = f (fun i ↦ (x i).1) * f' (fun i ↦ (x i).2) := by
  rfl

/-- The `n`-th tensor Kronecker power `f^{\otimes n}` of a homogeneous coordinate `k`-tensor
`f : (Fin k → V) → K` (L1829). -/
def tensorPow {K : Type*} [CommMonoid K] {k : ℕ} {V : Type*}
    (f : (Fin k → V) → K) (n : ℕ) (x : Fin k → Fin n → V) : K :=
  ∏ j : Fin n, f (fun i ↦ x i j)

lemma tensorPow_def {K : Type*} [CommMonoid K] {k : ℕ} {V : Type*}
    (f : (Fin k → V) → K) (n : ℕ) (x : Fin k → Fin n → V) :
    tensorPow f n x = ∏ j : Fin n, f (fun i ↦ x i j) := by
  rfl

@[simp]
lemma tensorPow_apply {K : Type*} [CommMonoid K] {k : ℕ} {V : Type*}
    (f : (Fin k → V) → K) (n : ℕ) (x : Fin k → Fin n → V) :
    tensorPow f n x = ∏ j : Fin n, f (fun i ↦ x i j) := by
  rfl

/-- Support characterization of `tensorPow f n` over a domain. -/
theorem support_tensorPow {K : Type*} [CommMonoidWithZero K] [Nontrivial K] [NoZeroDivisors K]
    {k : ℕ} {V : Type*} (f : (Fin k → V) → K) (n : ℕ) :
    Function.support (tensorPow f n) =
      {x : Fin k → Fin n → V | ∀ j : Fin n, (fun i ↦ x i j) ∈ Function.support f} := by
  ext x
  simp [Function.mem_support, Finset.prod_eq_zero_iff]

/-- The adjacency tensor of `G \boxtimes H` is `tensorKroneckerProd` of the adjacency tensors. -/
theorem DirectedHypergraph.strongProd_adjTensor (K : Type*) [Semiring K] {k : ℕ} {V₁ V₂ : Type*}
    (G : DirectedHypergraph k V₁) (H : DirectedHypergraph k V₂) :
    (G.strongProd H).adjTensor K = tensorKroneckerProd (G.adjTensor K) (H.adjTensor K) := by
  ext e
  rw [tensorKroneckerProd_apply]
  by_cases he : e ∈ (G.strongProd H).adjSupport
  · have hGH := DirectedHypergraph.mem_strongProd_adjSupport_iff.mp he
    have hG : (fun i ↦ (e i).1) ∈ G.adjSupport := hGH.1
    have hH : (fun i ↦ (e i).2) ∈ H.adjSupport := hGH.2
    rw [DirectedHypergraph.adjTensor_of_mem K he,
      DirectedHypergraph.adjTensor_of_mem K hG,
      DirectedHypergraph.adjTensor_of_mem K hH, one_mul]
  · rw [DirectedHypergraph.adjTensor_of_notMem K he]
    rw [DirectedHypergraph.mem_strongProd_adjSupport_iff, not_and_or] at he
    rcases he with hG | hH
    · have hG' : (fun i ↦ (e i).1) ∉ G.adjSupport := hG
      rw [DirectedHypergraph.adjTensor_of_notMem K hG', zero_mul]
    · have hH' : (fun i ↦ (e i).2) ∉ H.adjSupport := hH
      rw [DirectedHypergraph.adjTensor_of_notMem K hH', mul_zero]

/-- For `1 ≤ k`, the adjacency tensor of `H^{\boxtimes n}` equals `(H.adjTensor K)^{\otimes n}`. -/
theorem DirectedHypergraph.strongPow_adjTensor (K : Type*) [CommSemiring K] {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} (H : DirectedHypergraph k V) (n : ℕ) :
    (H.strongPow n).adjTensor K = tensorPow (H.adjTensor K) n := by
  classical
  ext x
  rw [tensorPow_def]
  by_cases hx : x ∈ (H.strongPow n).adjSupport
  · rw [DirectedHypergraph.adjTensor_of_mem K hx]
    rw [DirectedHypergraph.mem_strongPow_adjSupport_iff hk] at hx
    exact (Finset.prod_eq_one fun j _ ↦ DirectedHypergraph.adjTensor_of_mem K (hx j)).symm
  · rw [DirectedHypergraph.adjTensor_of_notMem K hx]
    rw [DirectedHypergraph.mem_strongPow_adjSupport_iff hk] at hx
    push Not at hx
    obtain ⟨j₀, hj₀⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀)
      (DirectedHypergraph.adjTensor_of_notMem K hj₀)).symm

/-! ### Coordinate tensor restriction and Example 28 -/

/-- Strassen's restriction preorder `f' \le f` on coordinate `k`-tensors, defined via canonical
`PiTensorProduct.RestrictsTo` across `PiTensorProduct.piFunEquiv` (L1786-1789). -/
def CoordRestrictsTo (K : Type*) [CommSemiring K] {k : ℕ} {I' I : Fin k → Type*}
    [∀ i, Finite (I' i)] [∀ i, Finite (I i)]
    (f' : (∀ i, I' i) → K) (f : (∀ i, I i) → K) : Prop :=
  PiTensorProduct.RestrictsTo K
    ((PiTensorProduct.piFunEquiv (R := K) I').symm f')
    ((PiTensorProduct.piFunEquiv (R := K) I).symm f)

lemma coordRestrictsTo_def (K : Type*) [CommSemiring K] {k : ℕ} {I' I : Fin k → Type*}
    [∀ i, Finite (I' i)] [∀ i, Finite (I i)]
    (f' : (∀ i, I' i) → K) (f : (∀ i, I i) → K) :
    CoordRestrictsTo K f' f = PiTensorProduct.RestrictsTo K
      ((PiTensorProduct.piFunEquiv (R := K) I').symm f')
      ((PiTensorProduct.piFunEquiv (R := K) I).symm f) := by
  rfl

theorem CoordRestrictsTo.refl {K : Type*} [CommSemiring K] {k : ℕ} {I : Fin k → Type*}
    [∀ i, Finite (I i)] (f : (∀ i, I i) → K) : CoordRestrictsTo K f f :=
  PiTensorProduct.RestrictsTo.refl _

theorem CoordRestrictsTo.trans {K : Type*} [CommSemiring K] {k : ℕ} {I₁ I₂ I₃ : Fin k → Type*}
    [∀ i, Finite (I₁ i)] [∀ i, Finite (I₂ i)] [∀ i, Finite (I₃ i)]
    {f₁ : (∀ i, I₁ i) → K} {f₂ : (∀ i, I₂ i) → K} {f₃ : (∀ i, I₃ i) → K}
    (h₁₂ : CoordRestrictsTo K f₁ f₂) (h₂₃ : CoordRestrictsTo K f₂ f₃) :
    CoordRestrictsTo K f₁ f₃ :=
  PiTensorProduct.RestrictsTo.trans h₁₂ h₂₃

/-- Equivalence between `CoordRestrictsTo` and the standard-basis linear-map formula in L1788. -/
theorem coordRestrictsTo_iff_exists_linearMap {K : Type*} [CommSemiring K] {k : ℕ}
    {I' I : Fin k → Type*} [∀ i, Finite (I' i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {f' : (∀ i, I' i) → K} {f : (∀ i, I i) → K} :
    CoordRestrictsTo K f' f ↔
      ∃ A : ∀ i : Fin k, (I i → K) →ₗ[K] (I' i → K),
        ∀ x : ∀ i, I' i,
          f' x = ∑ y : ∀ i, I i, (∏ i : Fin k, A i (Pi.single (y i) 1) (x i)) * f y := by
  rw [coordRestrictsTo_def, PiTensorProduct.restrictsTo_iff]
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, fun x ↦ ?_⟩
    have hx := congr_fun (congr_arg (PiTensorProduct.piFunEquiv (R := K) I') hA) x
    rw [LinearEquiv.apply_symm_apply, PiTensorProduct.piFunEquiv_symm_apply] at hx
    simp only [map_sum, map_smul, PiTensorProduct.map_tprod, Finset.sum_apply, Pi.smul_apply,
      PiTensorProduct.piFunEquiv_tprod_apply, smul_eq_mul] at hx
    rw [← hx]
    exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  · rintro ⟨A, hA⟩
    refine ⟨A, (PiTensorProduct.piFunEquiv (R := K) I').injective ?_⟩
    ext x
    rw [LinearEquiv.apply_symm_apply, hA x, PiTensorProduct.piFunEquiv_symm_apply]
    simp only [map_sum, map_smul, PiTensorProduct.map_tprod, Finset.sum_apply, Pi.smul_apply,
      PiTensorProduct.piFunEquiv_tprod_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

/-- Equivalence between `CoordRestrictsTo` and existence of factorwise matrices (L1788). -/
theorem coordRestrictsTo_iff_exists_matrix {K : Type*} [CommSemiring K] {k : ℕ}
    {I' I : Fin k → Type*} [∀ i, Finite (I' i)] [∀ i, Fintype (I i)]
    {f' : (∀ i, I' i) → K} {f : (∀ i, I i) → K} :
    CoordRestrictsTo K f' f ↔
      ∃ M : ∀ i : Fin k, Matrix (I' i) (I i) K,
        ∀ x : ∀ i, I' i, f' x = ∑ y : ∀ i, I i, (∏ i : Fin k, M i (x i) (y i)) * f y := by
  classical
  rw [coordRestrictsTo_iff_exists_linearMap]
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun i ↦ Matrix.of fun u v ↦ A i (Pi.single v 1) u, fun x ↦ by simpa using hA x⟩
  · rintro ⟨M, hM⟩
    refine ⟨fun i ↦ Matrix.toLin' (M i), fun x ↦ ?_⟩
    rw [hM x]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Compatibility of `CoordRestrictsTo` with `tensorKroneckerProd`. -/
theorem CoordRestrictsTo.tensorKroneckerProd {K : Type*} [CommSemiring K] {k : ℕ}
    {I₁' I₁ I₂' I₂ : Fin k → Type*}
    [∀ i, Finite (I₁' i)] [∀ i, Finite (I₁ i)] [∀ i, Finite (I₂' i)] [∀ i, Finite (I₂ i)]
    {f₁' : (∀ i, I₁' i) → K} {f₁ : (∀ i, I₁ i) → K}
    {f₂' : (∀ i, I₂' i) → K} {f₂ : (∀ i, I₂ i) → K}
    (h₁ : CoordRestrictsTo K f₁' f₁) (h₂ : CoordRestrictsTo K f₂' f₂) :
    CoordRestrictsTo K (Papers.arxiv_2111_08262.tensorKroneckerProd f₁' f₂')
      (Papers.arxiv_2111_08262.tensorKroneckerProd f₁ f₂) := by
  have : ∀ i, Fintype (I₁' i) := fun i ↦ Fintype.ofFinite (I₁' i)
  have : ∀ i, Fintype (I₁ i) := fun i ↦ Fintype.ofFinite (I₁ i)
  have : ∀ i, Fintype (I₂' i) := fun i ↦ Fintype.ofFinite (I₂' i)
  have : ∀ i, Fintype (I₂ i) := fun i ↦ Fintype.ofFinite (I₂ i)
  rw [coordRestrictsTo_iff_exists_matrix] at h₁ h₂ ⊢
  rcases h₁ with ⟨M₁, hM₁⟩
  rcases h₂ with ⟨M₂, hM₂⟩
  let M : ∀ i, Matrix (I₁' i × I₂' i) (I₁ i × I₂ i) K :=
    fun i ↦ Matrix.of fun p q ↦ M₁ i p.1 q.1 * M₂ i p.2 q.2
  refine ⟨M, fun x ↦ ?_⟩
  rw [tensorKroneckerProd_apply, hM₁, hM₂, Fintype.sum_mul_sum]
  let e : ((∀ i, I₁ i) × (∀ i, I₂ i)) ≃ ∀ i, I₁ i × I₂ i :=
    { toFun := fun pq i ↦ (pq.1 i, pq.2 i)
      invFun := fun y ↦ (fun i ↦ (y i).1, fun i ↦ (y i).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  conv_rhs =>
    rw [← e.sum_comp (fun y : ∀ i, I₁ i × I₂ i ↦
      (∏ i : Fin k, M i (x i) (y i)) * Papers.arxiv_2111_08262.tensorKroneckerProd f₁ f₂ y),
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
  simp only [e, M, Equiv.coe_fn_mk, Matrix.of_apply, tensorKroneckerProd_apply,
    Finset.prod_mul_distrib]
  ring

private lemma unitArray_restrictsTo_kroneckerProd (K : Type*) [CommSemiring K] {k : ℕ}
    (r s : ℕ) :
    CoordRestrictsTo K (unitArray K k (r * s))
      (tensorKroneckerProd (unitArray K k r) (unitArray K k s)) := by
  rw [coordRestrictsTo_iff_exists_matrix]
  refine ⟨fun _ ↦ Matrix.of fun a pq ↦ if finProdFinEquiv pq = a then 1 else 0, fun x ↦ ?_⟩
  let y₀ : Fin k → Fin r × Fin s := fun i ↦ finProdFinEquiv.symm (x i)
  rw [Finset.sum_eq_single y₀]
  · have hprod : (∏ i : Fin k, (if finProdFinEquiv (y₀ i) = x i then (1 : K) else 0)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        dsimp only [y₀]
        rw [finProdFinEquiv.apply_symm_apply]
        simp
    simp only [Matrix.of_apply, hprod, one_mul, tensorKroneckerProd_apply]
    by_cases hx : ∃ a : Fin (r * s), x = fun _ ↦ a
    · obtain ⟨a, rfl⟩ := hx
      simp [y₀]
    · rw [unitArray_of_not_const K hx]
      by_cases h1 : ∃ b : Fin r, (fun i ↦ (y₀ i).1) = fun _ ↦ b
      · by_cases h2 : ∃ c : Fin s, (fun i ↦ (y₀ i).2) = fun _ ↦ c
        · obtain ⟨b, hb⟩ := h1; obtain ⟨c, hc⟩ := h2
          refine False.elim (hx ⟨finProdFinEquiv (b, c), ?_⟩)
          ext i : 1
          have hy : y₀ i = (b, c) := Prod.ext (congr_fun hb i) (congr_fun hc i)
          have hy' := congr_arg finProdFinEquiv hy
          dsimp only [y₀] at hy'
          rw [finProdFinEquiv.apply_symm_apply] at hy'
          exact hy'
        · rw [unitArray_of_not_const K h2, mul_zero]
      · rw [unitArray_of_not_const K h1, zero_mul]
  · intro y _ hy
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
    have hne : finProdFinEquiv (y i₀) ≠ x i₀ := fun heq ↦
      hi₀ (by simpa [y₀] using congr_arg finProdFinEquiv.symm heq)
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hne]), zero_mul]
  · intro hy₀; exact False.elim (hy₀ (Finset.mem_univ y₀))

private lemma coordRestrictsTo_reindex {K : Type*} [CommSemiring K] {k : ℕ}
    {I₁ I₂ : Fin k → Type*} [∀ i, Finite (I₁ i)] [∀ i, Finite (I₂ i)]
    (e : ∀ i, I₁ i ≃ I₂ i) (f : (∀ i, I₁ i) → K) :
    CoordRestrictsTo K (fun y : ∀ i, I₂ i ↦ f (fun i ↦ (e i).symm (y i))) f := by
  classical
  have : ∀ i, Fintype (I₁ i) := fun i ↦ Fintype.ofFinite (I₁ i)
  have : ∀ i, Fintype (I₂ i) := fun i ↦ Fintype.ofFinite (I₂ i)
  rw [coordRestrictsTo_iff_exists_matrix]
  refine ⟨fun i ↦ Matrix.of fun y x ↦ if e i x = y then 1 else 0, fun y ↦ ?_⟩
  let x₀ : ∀ i, I₁ i := fun i ↦ (e i).symm (y i)
  rw [Finset.sum_eq_single x₀]
  · have hprod : (∏ i : Fin k, (if e i (x₀ i) = y i then (1 : K) else 0)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [x₀]
    simp [Matrix.of_apply, x₀]
  · intro x _ hx
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hne : e i₀ (x i₀) ≠ y i₀ := fun heq ↦
      hi₀ (by simpa [x₀] using congr_arg (e i₀).symm heq)
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hne]), zero_mul]
  · intro hx₀; exact False.elim (hx₀ (Finset.mem_univ x₀))

/-- Source `3`-tensor `f = e_0^{\otimes 3} + e_1^{\otimes 3}` in Example 28 (L1798). -/
def example28Source (K : Type*) [CommSemiring K] (x : Fin 3 → Fin 2) : K :=
  (∏ i : Fin 3, if x i = 0 then 1 else 0) + (∏ i : Fin 3, if x i = 1 then 1 else 0)

lemma example28Source_def (K : Type*) [CommSemiring K] (x : Fin 3 → Fin 2) :
    example28Source K x =
      (∏ i : Fin 3, if x i = 0 then 1 else 0) + (∏ i : Fin 3, if x i = 1 then 1 else 0) := by
  rfl

/-- Target `3`-tensor `f' = e_0 \otimes (e_0 \otimes e_0 + e_1 \otimes e_1)` in Example 28
(L1799). -/
def example28Target (K : Type*) [Semiring K] (x : Fin 3 → Fin 2) : K :=
  (if x 0 = 0 then 1 else 0) *
    ((if x 1 = 0 ∧ x 2 = 0 then 1 else 0) + (if x 1 = 1 ∧ x 2 = 1 then 1 else 0))

lemma example28Target_def (K : Type*) [Semiring K] (x : Fin 3 → Fin 2) :
    example28Target K x =
      (if x 0 = 0 then 1 else 0) *
        ((if x 1 = 0 ∧ x 2 = 0 then 1 else 0) + (if x 1 = 1 ∧ x 2 = 1 then 1 else 0)) := by
  rfl

/-- `example28Source K` coincides with the unit tensor `unitArray K 3 2`. -/
theorem example28Source_eq_unitArray (K : Type*) [CommSemiring K] :
    example28Source K = unitArray K 3 2 := by
  ext x
  rw [example28Source_def, Fin.prod_univ_three, Fin.prod_univ_three]
  have h2 : ∀ v : Fin 2, v = 0 ∨ v = 1 := fun v ↦ by fin_cases v <;> simp
  by_cases h01 : x 0 = x 1 ∧ x 1 = x 2
  · have hc : x = fun _ ↦ x 0 :=
      funext fun i ↦ by fin_cases i <;> [rfl; exact h01.1.symm; exact (h01.1.trans h01.2).symm]
    rw [hc, unitArray_const]
    rcases h2 (x 0) with h | h <;> simp [h]
  · have hnc : ¬ ∃ a : Fin 2, x = fun _ ↦ a := by
      rintro ⟨a, rfl⟩; exact h01 ⟨rfl, rfl⟩
    rw [unitArray_of_not_const K hnc]
    rcases h2 (x 0) with hx0 | hx0 <;> rcases h2 (x 1) with hx1 | hx1 <;>
      rcases h2 (x 2) with hx2 | hx2 <;> simp_all

/-- Example 28 (L1794-1802): `example28Target K` restricts from `example28Source K` via
`A^{(0)}(e_0) = e_0`, `A^{(0)}(e_1) = e_0`, and `A^{(1)} = A^{(2)} = \mathrm{id}`. -/
theorem coordRestrictsTo_example28 (K : Type*) [CommSemiring K] :
    CoordRestrictsTo K (example28Target K) (example28Source K) := by
  rw [coordRestrictsTo_iff_exists_linearMap]
  let A0 : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun v ↦ Pi.single 0 (v 0 + v 1)
      map_add' := fun u v ↦ by ext j; fin_cases j <;> simp; ring
      map_smul' := fun c v ↦ by ext j; fin_cases j <;> simp [mul_add] }
  let A : ∀ _ : Fin 3, (Fin 2 → K) →ₗ[K] (Fin 2 → K) := fun i ↦ if i = 0 then A0 else LinearMap.id
  refine ⟨A, fun x ↦ ?_⟩
  rw [example28Source_eq_unitArray]
  have hsum : (∑ y : Fin 3 → Fin 2,
      (∏ i : Fin 3, A i (Pi.single (y i) 1) (x i)) * unitArray K 3 2 y) =
      (∏ i : Fin 3, A i (Pi.single (0 : Fin 2) 1) (x i)) +
      (∏ i : Fin 3, A i (Pi.single (1 : Fin 2) 1) (x i)) := by
    rw [← Finset.sum_subset (Finset.subset_univ
      ({(fun _ : Fin 3 ↦ (0 : Fin 2)), (fun _ : Fin 3 ↦ (1 : Fin 2))} : Finset (Fin 3 → Fin 2))),
      Finset.sum_pair (by decide)]
    · simp
    · intro y _ hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      have hnc : ¬ ∃ a : Fin 2, y = fun _ ↦ a := by
        rintro ⟨a, rfl⟩; fin_cases a <;> simp at hy
      rw [unitArray_of_not_const K hnc, mul_zero]
  rw [hsum, Fin.prod_univ_three, Fin.prod_univ_three, example28Target_def]
  have h2 : ∀ v : Fin 2, v = 0 ∨ v = 1 := fun v ↦ by fin_cases v <;> simp
  rcases h2 (x 0) with hx0 | hx0 <;> rcases h2 (x 1) with hx1 | hx1 <;>
    rcases h2 (x 2) with hx2 | hx2 <;> simp [A, A0, hx0, hx1, hx2]

/-! ### Tensor subrank, tensor rank, matrix rank at `k = 2`, and asymptotic subrank -/

/-- Strassen's subrank `Q(f)` of a coordinate `k`-tensor `f` over a field `K`, defined via
`PiTensorProduct.subrank` (L1812). -/
noncomputable def arraySubrank (K : Type*) [Field K] {k : ℕ} {I : Fin k → Type*}
    [∀ i, Finite (I i)] (f : (∀ i, I i) → K) : ℕ :=
  PiTensorProduct.subrank K ((PiTensorProduct.piFunEquiv (R := K) I).symm f)

lemma arraySubrank_def (K : Type*) [Field K] {k : ℕ} {I : Fin k → Type*}
    [∀ i, Finite (I i)] (f : (∀ i, I i) → K) :
    arraySubrank K f =
      PiTensorProduct.subrank K ((PiTensorProduct.piFunEquiv (R := K) I).symm f) := by
  rfl

/-- Bridge identifying `arraySubrank` on `Fin (d i)` factors with `PiTensorProduct.coordSubrank`. -/
theorem arraySubrank_eq_coordSubrank (K : Type*) [Field K] {k : ℕ} {d : Fin k → ℕ}
    (f : (∀ i : Fin k, Fin (d i)) → K) :
    arraySubrank K f = PiTensorProduct.coordSubrank K f := by
  rfl

/-- Characterization `r ≤ arraySubrank K f ↔ CoordRestrictsTo K (unitArray K k r) f` (`2 ≤ k`). -/
theorem le_arraySubrank_iff {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) {I : Fin k → Type*}
    [∀ i, Finite (I i)] {f : (∀ i, I i) → K} {r : ℕ} :
    r ≤ arraySubrank K f ↔ CoordRestrictsTo K (unitArray K k r) f := by
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  rw [arraySubrank_def, PiTensorProduct.le_subrank_iff hcard, PiTensorProduct.hasSubrankAtLeast_def,
    coordRestrictsTo_def, piFunEquiv_symm_unitArray K (by omega) r]

/-- Monotonicity of `arraySubrank` under `CoordRestrictsTo` (`2 ≤ k`). -/
theorem arraySubrank_mono_of_coordRestrictsTo {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    {I' I : Fin k → Type*} [∀ i, Finite (I' i)] [∀ i, Finite (I i)]
    {f' : (∀ i, I' i) → K} {f : (∀ i, I i) → K} (h : CoordRestrictsTo K f' f) :
    arraySubrank K f' ≤ arraySubrank K f :=
  PiTensorProduct.subrank_mono_of_restrictsTo (by simpa using hk) h

@[simp]
theorem arraySubrank_unitArray (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    arraySubrank K (unitArray K k r) = r := by
  rw [arraySubrank_def, piFunEquiv_symm_unitArray K (by omega) r]
  exact PiTensorProduct.subrank_diagTensor (by simpa using hk) r

@[simp]
theorem arraySubrank_zero (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) {I : Fin k → Type*}
    [∀ i, Finite (I i)] :
    arraySubrank K (0 : (∀ i, I i) → K) = 0 := by
  rw [arraySubrank_def, map_zero]
  exact PiTensorProduct.subrank_zero (by simpa using hk)

@[simp]
theorem arraySubrank_eq_zero_iff {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) {I : Fin k → Type*}
    [∀ i, Finite (I i)] {f : (∀ i, I i) → K} :
    arraySubrank K f = 0 ↔ f = 0 := by
  rw [arraySubrank_def, PiTensorProduct.subrank_eq_zero_iff (by simpa using hk),
    LinearEquiv.map_eq_zero_iff]

/-- Dimension upper bound `arraySubrank K f ≤ Fintype.card (I i₀)` (`2 ≤ k`, L1817). -/
theorem arraySubrank_le_card {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) {I : Fin k → Type*}
    [∀ i, Fintype (I i)] (i₀ : Fin k) (f : (∀ i, I i) → K) :
    arraySubrank K f ≤ Fintype.card (I i₀) := by
  simpa [arraySubrank_def] using PiTensorProduct.subrank_le_finrank i₀ (by simpa using hk)
    ((PiTensorProduct.piFunEquiv (R := K) I).symm f)

/-- Tensor rank `R(f) = \min \{r \in \mathbb{N} : f \le \langle r \rangle\}` of a coordinate
`k`-tensor `f` (L1815). -/
noncomputable def arrayRank (K : Type*) [CommSemiring K] {k : ℕ} {I : Fin k → Type*}
    [∀ i, Finite (I i)] (f : (∀ i, I i) → K) : ℕ :=
  sInf {r : ℕ | CoordRestrictsTo K f (unitArray K k r)}

lemma arrayRank_def (K : Type*) [CommSemiring K] {k : ℕ} {I : Fin k → Type*}
    [∀ i, Finite (I i)] (f : (∀ i, I i) → K) :
    arrayRank K f = sInf {r : ℕ | CoordRestrictsTo K f (unitArray K k r)} := by
  rfl

/-- Restricting from `unitArray K k r` is equivalent to `PiTensorProduct.HasTensorRankAtMost`
(`1 ≤ k`, L1816). -/
theorem coordRestrictsTo_unitArray_iff_hasTensorRankAtMost {K : Type*} [CommSemiring K] {k : ℕ}
    (hk : 1 ≤ k) {I : Fin k → Type*} [∀ i, Finite (I i)] {f : (∀ i, I i) → K} {r : ℕ} :
    CoordRestrictsTo K f (unitArray K k r) ↔
      PiTensorProduct.HasTensorRankAtMost K (fun i ↦ I i → K) r
        ((PiTensorProduct.piFunEquiv (R := K) I).symm f) := by
  rw [coordRestrictsTo_def, piFunEquiv_symm_unitArray K hk r, PiTensorProduct.restrictsTo_iff,
    PiTensorProduct.hasTensorRankAtMost_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun a i ↦ φ i (Pi.single a 1), ?_⟩
    rw [← hφ, PiTensorProduct.diagTensor_def, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (PiTensorProduct.map_tprod φ _).symm
  · rintro ⟨u, hu⟩
    refine ⟨fun i ↦ (Pi.basisFun K (Fin r)).constr K (fun a ↦ u a i), ?_⟩
    rw [← hu, PiTensorProduct.diagTensor_def, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [PiTensorProduct.map_tprod]
    congr 1; ext i x
    simpa using congr_fun ((Pi.basisFun K (Fin r)).constr_basis K (fun b ↦ u b i) a) x

/-- `arrayRank K f` coincides with `PiTensorProduct.tensorRank` (`1 ≤ k`, L1816). -/
theorem arrayRank_eq_tensorRank {K : Type*} [CommSemiring K] {k : ℕ} (hk : 1 ≤ k)
    {I : Fin k → Type*} [∀ i, Finite (I i)] (f : (∀ i, I i) → K) :
    arrayRank K f = PiTensorProduct.tensorRank K (fun i ↦ I i → K)
      ((PiTensorProduct.piFunEquiv (R := K) I).symm f) := by
  simp only [arrayRank_def, PiTensorProduct.tensorRank_def,
    coordRestrictsTo_unitArray_iff_hasTensorRankAtMost hk]

/-- Characterization `arrayRank K f ≤ r ↔ CoordRestrictsTo K f (unitArray K k r)` (`1 ≤ k`). -/
theorem arrayRank_le_iff {K : Type*} [CommSemiring K] {k : ℕ} (hk : 1 ≤ k)
    {I : Fin k → Type*} [∀ i, Finite (I i)] {f : (∀ i, I i) → K} {r : ℕ} :
    arrayRank K f ≤ r ↔ CoordRestrictsTo K f (unitArray K k r) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [arrayRank_eq_tensorRank hk, PiTensorProduct.tensorRank_le_iff,
    coordRestrictsTo_unitArray_iff_hasTensorRankAtMost hk]

/-- For `2 ≤ k` over a field `K`, `arraySubrank K f ≤ arrayRank K f` (L1817). -/
theorem arraySubrank_le_arrayRank {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    {I : Fin k → Type*} [∀ i, Finite (I i)] (f : (∀ i, I i) → K) :
    arraySubrank K f ≤ arrayRank K f := by
  have hmem : CoordRestrictsTo K f (unitArray K k (arrayRank K f)) :=
    (arrayRank_le_iff (by omega)).mp le_rfl
  exact (arraySubrank_mono_of_coordRestrictsTo hk hmem).trans_eq (arraySubrank_unitArray K hk _)

/-- Matrix associated to a `2`-tensor `f : (∀ i : Fin 2, I i) → K`. -/
def matrixOfTwoArray {K : Type*} {I : Fin 2 → Type*} (f : (∀ i : Fin 2, I i) → K) :
    Matrix (I 0) (I 1) K :=
  Matrix.of fun x y ↦ f (Fin.cases x (Fin.cases y finZeroElim))

lemma matrixOfTwoArray_def {K : Type*} {I : Fin 2 → Type*} (f : (∀ i : Fin 2, I i) → K) :
    matrixOfTwoArray f = Matrix.of fun x y ↦ f (Fin.cases x (Fin.cases y finZeroElim)) := by
  rfl

/-- For `k = 2`, both `arraySubrank` and `arrayRank` coincide with `Matrix.rank` (L1817). -/
theorem arraySubrank_and_arrayRank_two_eq_matrix_rank {K : Type*} [Field K]
    {I : Fin 2 → Type*} [∀ i, Fintype (I i)] (f : (∀ i : Fin 2, I i) → K) :
    arraySubrank K f = (matrixOfTwoArray f).rank ∧
      arrayRank K f = (matrixOfTwoArray f).rank := by
  classical
  set M := matrixOfTwoArray f
  set r := M.rank
  have hf_eq : ∀ z : ∀ i : Fin 2, I i, f z = M (z 0) (z 1) := fun z ↦ by
    have hz : z = Fin.cases (z 0) (Fin.cases (z 1) finZeroElim) := by
      ext i; refine Fin.cases rfl (fun j ↦ Fin.cases rfl finZeroElim j) i
    conv_lhs => rw [hz]
    rfl
  let W := LinearMap.range M.mulVecLin
  have hdim : Module.finrank K W = r := rfl
  let b : Module.Basis (Fin r) K W :=
    (Module.finBasis K W).reindex (Fintype.equivFinOfCardEq (by simp [hdim]))
  have hrank_le : arrayRank K f ≤ r := by
    rw [arrayRank_le_iff (by decide),
      coordRestrictsTo_unitArray_iff_hasTensorRankAtMost (by decide),
      PiTensorProduct.hasTensorRankAtMost_iff]
    let c : Fin r → I 1 → K := fun a y ↦
      b.repr ⟨M.mulVec (Pi.single y 1), ⟨Pi.single y 1, rfl⟩⟩ a
    refine ⟨fun a i ↦ Fin.cases (fun x ↦ (b a).1 x) (Fin.cases (c a) finZeroElim) i, ?_⟩
    apply (PiTensorProduct.piFunEquiv (R := K) I).injective
    ext z
    simp only [map_sum, Finset.sum_apply, PiTensorProduct.piFunEquiv_tprod_apply,
      LinearEquiv.apply_symm_apply, Fin.prod_univ_two, Fin.cases_zero]
    have hcol : M (z 0) (z 1) = M.mulVec (Pi.single (z 1) 1) (z 0) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hrepr := congr_fun (congr_arg Subtype.val
      (b.sum_repr ⟨M.mulVec (Pi.single (z 1) 1), ⟨Pi.single (z 1) 1, rfl⟩⟩)) (z 0)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hrepr
    rw [hf_eq z, hcol, ← hrepr]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hle_subrank : r ≤ arraySubrank K f := by
    rw [le_arraySubrank_iff (by decide), coordRestrictsTo_iff_exists_matrix]
    choose w hw using fun a : Fin r ↦ (b a).2
    obtain ⟨π, hπ⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
    let α : Fin r → (I 0 → K) →ₗ[K] K := fun a ↦ (b.coord a).comp π
    have hα : ∀ a a' : Fin r, α a (b a').1 = if a = a' then 1 else 0 := fun a a' ↦ by
      have hπb : π (b a').1 = b a' := LinearMap.congr_fun hπ (b a')
      simp [α, hπb, Finsupp.single_apply, eq_comm]
    let Amat : ∀ i : Fin 2, Matrix (Fin r) (I i) K :=
      Fin.cases (Matrix.of fun a x ↦ α a (Pi.single x 1))
        (Fin.cases (Matrix.of fun a y ↦ w a y) finZeroElim)
    refine ⟨Amat, fun z ↦ ?_⟩
    let e : (I 0 × I 1) ≃ ∀ i : Fin 2, I i :=
      { toFun := fun p ↦ Fin.cases p.1 (Fin.cases p.2 finZeroElim)
        invFun := fun g ↦ (g 0, g 1)
        left_inv := fun _ ↦ rfl
        right_inv := fun g ↦ by ext i; exact Fin.cases rfl (fun j ↦ Fin.cases rfl finZeroElim j) i }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hcalc : (∑ x : I 0, ∑ y : I 1,
        (α (z 0) (Pi.single x 1) * w (z 1) y) * M x y) =
        α (z 0) (M.mulVec (w (z 1))) := by
      have hv : M.mulVec (w (z 1)) =
          ∑ x : I 0, (∑ y : I 1, M x y * w (z 1) y) • Pi.single x (1 : K) := by
        ext x'; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_smul, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    have hprod_simp : (∑ x : I 0, ∑ y : I 1,
        (∏ i : Fin 2, Amat i (z i) (e (x, y) i)) * f (e (x, y))) =
        ∑ x : I 0, ∑ y : I 1, (α (z 0) (Pi.single x 1) * w (z 1) y) * M x y :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
        rw [Fin.prod_univ_two]; rfl
    rw [hprod_simp, hcalc, (show M.mulVec (w (z 1)) = (b (z 1)).1 from hw (z 1)), hα]
    by_cases hz : z 0 = z 1
    · have hc : z = fun _ ↦ z 0 := by ext i : 1; fin_cases i <;> [rfl; exact hz.symm]
      conv_lhs => rw [hc]
      rw [unitArray_const]; simp [hz]
    · have hnc : ¬ ∃ a : Fin r, z = fun _ ↦ a := by
        rintro ⟨a, ha⟩; exact hz ((congr_fun ha 0).trans (congr_fun ha 1).symm)
      rw [unitArray_of_not_const K hnc]; simp [hz]
  have hsub_le := arraySubrank_le_arrayRank (K := K) (by decide) f
  exact ⟨le_antisymm (hsub_le.trans hrank_le) hle_subrank,
    le_antisymm hrank_le (hle_subrank.trans hsub_le)⟩

/-- Strict separation `arraySubrank < arrayRank` at `k = 3` witnessed by `example28Target K`
(L1817): `arraySubrank K (example28Target K) = 1` whereas `arrayRank K (example28Target K) = 2`. -/
theorem arraySubrank_and_arrayRank_example28Target (K : Type*) [Field K] :
    arraySubrank K (example28Target K) = 1 ∧ arrayRank K (example28Target K) = 2 := by
  have hne : example28Target K ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 ![0, 0, 0]; simp [example28Target_def] at this
  have hsub_pos : 1 ≤ arraySubrank K (example28Target K) :=
    Nat.one_le_iff_ne_zero.mpr ((arraySubrank_eq_zero_iff (by decide)).not.mpr hne)
  have hsub_le_one : arraySubrank K (example28Target K) ≤ 1 := by
    let d : Fin 3 → ℕ := ![1, 2, 2]
    let f₁ : (∀ i : Fin 3, Fin (d i)) → K := fun y ↦
      (if (y 1).val = 0 ∧ (y 2).val = 0 then 1 else 0) +
        (if (y 1).val = 1 ∧ (y 2).val = 1 then 1 else 0)
    have hres : CoordRestrictsTo K (example28Target K) f₁ := by
      rw [coordRestrictsTo_iff_exists_matrix]
      refine ⟨fun i ↦ Matrix.of fun a b ↦
          if i = 0 then (if a.val = 0 then 1 else 0)
          else (if a.val = b.val then 1 else 0), fun x ↦ ?_⟩
      let y₀ : ∀ i : Fin 3, Fin (d i) := fun i ↦
        ⟨if i = 0 then 0 else (x i).val, by
          fin_cases i
          · exact Nat.zero_lt_one
          · exact (x 1).isLt
          · exact (x 2).isLt⟩
      rw [Finset.sum_eq_single y₀]
      · simp only [Fin.prod_univ_three, Matrix.of_apply, ↓reduceIte]
        have hx0 : (x 0).val = 0 ∨ (x 0).val = 1 := by omega
        have hx1 : (x 1).val = 0 ∨ (x 1).val = 1 := by omega
        have hx2 : (x 2).val = 0 ∨ (x 2).val = 1 := by omega
        rw [example28Target_def]
        dsimp only [f₁, y₀]
        rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;>
          simp [h0, h1, h2, Fin.ext_iff]
      · intro y _ hy
        have hy0 : y 0 = y₀ 0 := Fin.ext (by
          have hyl : (y 0).val < 1 := (y 0).isLt
          have hy0l : (y₀ 0).val < 1 := (y₀ 0).isLt
          omega)
        have hne12 : y 1 ≠ y₀ 1 ∨ y 2 ≠ y₀ 2 := by
          by_contra hall; push Not at hall; apply hy
          ext i : 1
          fin_cases i <;> [exact hy0; exact hall.1; exact hall.2]
        rcases hne12 with h1 | h2
        · have hv : (x 1).val ≠ (y 1).val := fun hv ↦
            h1 (Fin.ext (by dsimp only [y₀]; simp [hv]))
          rw [Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [hv]), zero_mul]
        · have hv : (x 2).val ≠ (y 2).val := fun hv ↦
            h2 (Fin.ext (by dsimp only [y₀]; simp [hv]))
          rw [Finset.prod_eq_zero (Finset.mem_univ 2) (by simp [hv]), zero_mul]
      · intro hy₀; exact False.elim (hy₀ (Finset.mem_univ y₀))
    exact (arraySubrank_mono_of_coordRestrictsTo (by decide) hres).trans
      ((arraySubrank_le_card (by decide) 0 f₁).trans_eq
        (by dsimp only [d]; exact Fintype.card_fin 1))
  have hrank_le_two : arrayRank K (example28Target K) ≤ 2 := by
    rw [arrayRank_le_iff (by decide), ← example28Source_eq_unitArray]
    exact coordRestrictsTo_example28 K
  have hrank_gt_one : ¬ arrayRank K (example28Target K) ≤ 1 := by
    rw [arrayRank_le_iff (by decide),
      coordRestrictsTo_unitArray_iff_hasTensorRankAtMost (by decide),
      PiTensorProduct.hasTensorRankAtMost_iff]
    rintro ⟨u, hu⟩
    have hev : ∀ x1 x2 : Fin 2, example28Target K ![0, x1, x2] =
        u 0 0 0 * u 0 1 x1 * u 0 2 x2 := fun x1 x2 ↦ by
      have h := congr_fun (congr_arg (PiTensorProduct.piFunEquiv (R := K) _) hu) ![0, x1, x2]
      simpa [Fin.sum_univ_one, Fin.prod_univ_three, mul_assoc] using h.symm
    have h00 : u 0 0 0 * u 0 1 0 * u 0 2 0 = 1 := by
      simpa [example28Target_def] using (hev 0 0).symm
    have h11 : u 0 0 0 * u 0 1 1 * u 0 2 1 = 1 := by
      simpa [example28Target_def] using (hev 1 1).symm
    have h01 : u 0 0 0 * u 0 1 0 * u 0 2 1 = 0 := by
      simpa [example28Target_def] using (hev 0 1).symm
    have hmul : (u 0 0 0 * u 0 1 0 * u 0 2 0) * (u 0 0 0 * u 0 1 1 * u 0 2 1) =
        (u 0 0 0 * u 0 1 0 * u 0 2 1) * (u 0 0 0 * u 0 1 1 * u 0 2 0) := by ring
    rw [h00, h11, h01, one_mul, zero_mul] at hmul
    exact one_ne_zero hmul
  exact ⟨le_antisymm hsub_le_one hsub_pos, by omega⟩

/-- Supermultiplicativity of `arraySubrank` under `tensorKroneckerProd` (`2 ≤ k`, L1831). -/
theorem arraySubrank_mul_le_tensorKroneckerProd {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    {I₁ I₂ : Fin k → Type*} [∀ i, Finite (I₁ i)] [∀ i, Finite (I₂ i)]
    (f₁ : (∀ i, I₁ i) → K) (f₂ : (∀ i, I₂ i) → K) :
    arraySubrank K f₁ * arraySubrank K f₂ ≤ arraySubrank K (tensorKroneckerProd f₁ f₂) := by
  rw [le_arraySubrank_iff hk]
  have h₁ : CoordRestrictsTo K (unitArray K k (arraySubrank K f₁)) f₁ :=
    (le_arraySubrank_iff hk).mp le_rfl
  have h₂ : CoordRestrictsTo K (unitArray K k (arraySubrank K f₂)) f₂ :=
    (le_arraySubrank_iff hk).mp le_rfl
  exact (unitArray_restrictsTo_kroneckerProd K _ _).trans (h₁.tensorKroneckerProd h₂)

@[simp]
theorem arraySubrank_tensorPow_one {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    {V : Type*} [Finite V] (f : (Fin k → V) → K) :
    arraySubrank K (tensorPow f 1) = arraySubrank K f := by
  let e : Fin k → (V ≃ (Fin 1 → V)) := fun _ ↦ (Equiv.funUnique (Fin 1) V).symm
  have h1 : tensorPow f 1 = fun y : Fin k → Fin 1 → V ↦ f (fun i ↦ (e i).symm (y i)) := by
    ext y; simp [e]
  have h2 : f = fun x : Fin k → V ↦ tensorPow f 1 (fun i ↦ e i (x i)) := by
    ext x; simp [e]
  refine le_antisymm ?_ ?_
  · rw [h1]; exact arraySubrank_mono_of_coordRestrictsTo hk (coordRestrictsTo_reindex e f)
  · conv_lhs => rw [h2]
    exact arraySubrank_mono_of_coordRestrictsTo hk
      (coordRestrictsTo_reindex (fun i ↦ (e i).symm) (tensorPow f 1))

/-- Supermultiplicativity of `arraySubrank` across tensor powers (`2 ≤ k`, L1831). -/
theorem arraySubrank_tensorPow_mul_le {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    {V : Type*} [Finite V] (f : (Fin k → V) → K) (m n : ℕ) :
    arraySubrank K (tensorPow f m) * arraySubrank K (tensorPow f n) ≤
      arraySubrank K (tensorPow f (m + n)) := by
  let e : Fin k → ((Fin m → V) × (Fin n → V) ≃ (Fin (m + n) → V)) :=
    fun _ ↦ Fin.appendEquiv m n
  have hrew : tensorKroneckerProd (tensorPow f m) (tensorPow f n) =
      fun pq : Fin k → (Fin m → V) × (Fin n → V) ↦
        tensorPow f (m + n) (fun i ↦ ((e i).symm).symm (pq i)) := by
    ext pq
    simp only [tensorPow_def, tensorKroneckerProd_apply, Fin.prod_univ_add, e, Equiv.symm_symm]
    congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ ?_ <;> congr 1 <;> ext i <;>
      simp [Fin.appendEquiv]
  have hres : CoordRestrictsTo K
      (fun pq : Fin k → (Fin m → V) × (Fin n → V) ↦
        tensorPow f (m + n) (fun i ↦ ((e i).symm).symm (pq i)))
      (tensorPow f (m + n)) :=
    coordRestrictsTo_reindex (I₁ := fun _ ↦ Fin (m + n) → V)
      (I₂ := fun _ ↦ (Fin m → V) × (Fin n → V)) (fun i ↦ (e i).symm) (tensorPow f (m + n))
  refine (arraySubrank_mul_le_tensorKroneckerProd hk (tensorPow f m) (tensorPow f n)).trans ?_
  rw [hrew]
  exact arraySubrank_mono_of_coordRestrictsTo hk hres

/-- Strassen's asymptotic subrank `\tilde{Q}(f) = \sup_{n \ge 1} Q(f^{\otimes n})^{1/n}` (L1829). -/
noncomputable def asympSubrank (K : Type*) [Field K] {k : ℕ} {V : Type*} [Finite V]
    (f : (Fin k → V) → K) : ℝ :=
  ⨆ n : {n : ℕ // 1 ≤ n}, (arraySubrank K (tensorPow f n.1) : ℝ) ^ (1 / (n.1 : ℝ))

lemma asympSubrank_def (K : Type*) [Field K] {k : ℕ} {V : Type*} [Finite V]
    (f : (Fin k → V) → K) :
    asympSubrank K f =
      ⨆ n : {n : ℕ // 1 ≤ n}, (arraySubrank K (tensorPow f n.1) : ℝ) ^ (1 / (n.1 : ℝ)) := by
  rfl

theorem asympSubrank_nonneg (K : Type*) [Field K] {k : ℕ} {V : Type*} [Finite V]
    (f : (Fin k → V) → K) : 0 ≤ asympSubrank K f :=
  Real.iSup_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma rpow_arraySubrank_tensorPow_le_card (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k)
    {V : Type*} [Fintype V] (f : (Fin k → V) → K) {n : ℕ} (hn : 1 ≤ n) :
    (arraySubrank K (tensorPow f n) : ℝ) ^ (1 / (n : ℝ)) ≤ (Fintype.card V : ℝ) :=
  nat_rpow_one_div_le_of_le_pow hn
    ((arraySubrank_le_card hk ⟨0, by omega⟩ (tensorPow f n)).trans (by simp))

private lemma bddAbove_arraySubrank_tensorPow_rpow (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k)
    {V : Type*} [Finite V] (f : (Fin k → V) → K) :
    BddAbove (Set.range fun n : {n : ℕ // 1 ≤ n} ↦
      (arraySubrank K (tensorPow f n.1) : ℝ) ^ (1 / (n.1 : ℝ))) := by
  cases nonempty_fintype V
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  exact rpow_arraySubrank_tensorPow_le_card K hk f hn

theorem asympSubrank_le_card (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    (f : (Fin k → V) → K) : asympSubrank K f ≤ (Fintype.card V : ℝ) := by
  have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
  exact ciSup_le fun ⟨n, hn⟩ ↦ rpow_arraySubrank_tensorPow_le_card K hk f hn

theorem rpow_arraySubrank_tensorPow_le_asympSubrank (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k)
    {V : Type*} [Finite V] (f : (Fin k → V) → K) {n : ℕ} (hn : 1 ≤ n) :
    (arraySubrank K (tensorPow f n) : ℝ) ^ (1 / (n : ℝ)) ≤ asympSubrank K f := by
  cases nonempty_fintype V
  exact le_ciSup (bddAbove_arraySubrank_tensorPow_rpow K hk f) ⟨n, hn⟩

/-- Fekete's lemma for asymptotic subrank (L1829-1831):
`Q(f^{\otimes n})^{1/n} \to \tilde{Q}(f)` as `n \to \infty`. -/
theorem tendsto_arraySubrank_tensorPow_rpow (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k)
    {V : Type*} [Finite V] (f : (Fin k → V) → K) :
    Tendsto (fun n : ℕ ↦ (arraySubrank K (tensorPow f n) : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (asympSubrank K f)) := by
  cases nonempty_fintype V
  refine tendsto_rpow_iSup_of_supermul (B := Fintype.card V) ?_ ?_ ?_
  · intro hz n hn
    rw [arraySubrank_tensorPow_one hk, arraySubrank_eq_zero_iff hk] at hz
    subst hz
    have hpow0 : tensorPow (0 : (Fin k → V) → K) n = 0 := by
      ext x; rw [tensorPow_def, Pi.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) rfl
    rw [hpow0, arraySubrank_zero K hk]
  · exact fun m n _ _ ↦ arraySubrank_tensorPow_mul_le hk f m n
  · exact fun n _ ↦ (arraySubrank_le_card hk ⟨0, by omega⟩ (tensorPow f n)).trans (by simp)

/-! ### General `k`-fold slice rank and asymptotic slice rank -/

/-- A coordinate `k`-tensor `g` has slice rank one if `g(x) = u(x_i) \cdot v(x_{-i})` for some
coordinate `i : Fin k` (L1834). -/
def IsSliceRankOne (K : Type*) [Mul K] {k : ℕ} {I : Fin k → Type*}
    (g : (∀ j : Fin k, I j) → K) : Prop :=
  ∃ (i : Fin k) (u : I i → K) (v : (∀ j : {j : Fin k // j ≠ i}, I j.1) → K),
    ∀ x : ∀ j : Fin k, I j, g x = u (x i) * v (fun j ↦ x j.1)

lemma isSliceRankOne_def (K : Type*) [Mul K] {k : ℕ} {I : Fin k → Type*}
    (g : (∀ j : Fin k, I j) → K) :
    IsSliceRankOne K g =
      ∃ (i : Fin k) (u : I i → K) (v : (∀ j : {j : Fin k // j ≠ i}, I j.1) → K),
        ∀ x : ∀ j : Fin k, I j, g x = u (x i) * v (fun j ↦ x j.1) := by
  rfl

/-- A coordinate `k`-tensor `f` has `k`-fold slice rank at most `r` if `f` is a sum of `r`
slice-rank-one tensors (L1834). -/
def HasKSliceRankLe (K : Type*) [CommSemiring K] {k : ℕ} {I : Fin k → Type*}
    (f : (∀ j : Fin k, I j) → K) (r : ℕ) : Prop :=
  ∃ g : Fin r → (∀ j : Fin k, I j) → K, (∀ t : Fin r, IsSliceRankOne K (g t)) ∧ f = ∑ t : Fin r, g t

lemma hasKSliceRankLe_def (K : Type*) [CommSemiring K] {k : ℕ} {I : Fin k → Type*}
    (f : (∀ j : Fin k, I j) → K) (r : ℕ) :
    HasKSliceRankLe K f r =
      ∃ g : Fin r → (∀ j : Fin k, I j) → K,
        (∀ t : Fin r, IsSliceRankOne K (g t)) ∧ f = ∑ t : Fin r, g t := by
  rfl

theorem HasKSliceRankLe.mono {K : Type*} [CommSemiring K] {k : ℕ} (hk : 1 ≤ k)
    {I : Fin k → Type*} {f : (∀ j : Fin k, I j) → K} {r s : ℕ}
    (hf : HasKSliceRankLe K f r) (hrs : r ≤ s) : HasKSliceRankLe K f s := by
  rcases hf with ⟨g, hg, rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrs
  refine ⟨Fin.addCases g (fun _ ↦ 0), fun t ↦ ?_, ?_⟩
  · induction t using Fin.addCases with
    | left a => simpa using hg a
    | right _ => exact ⟨⟨0, hk⟩, 0, 0, fun _ ↦ by simp⟩
  · rw [Fin.sum_univ_add]; simp

/-- Every finite coordinate `k`-tensor (`1 ≤ k`) has `HasKSliceRankLe` bounded by `Fintype.card`. -/
theorem hasKSliceRankLe_card {K : Type*} [CommSemiring K] {k : ℕ} {I : Fin k → Type*}
    (i₀ : Fin k) [Fintype (I i₀)] (f : (∀ j : Fin k, I j) → K) :
    HasKSliceRankLe K f (Fintype.card (I i₀)) := by
  classical
  let e : Fin (Fintype.card (I i₀)) ≃ I i₀ := (Fintype.equivFin (I i₀)).symm
  refine ⟨fun t x ↦ (if x i₀ = e t then 1 else 0) * f (Function.update x i₀ (e t)),
    fun t ↦ ⟨i₀, fun z ↦ if z = e t then 1 else 0,
      fun y ↦ f (fun j ↦ if h : j = i₀ then h ▸ e t else y ⟨j, h⟩), fun _ ↦ rfl⟩, ?_⟩
  ext x
  rw [Finset.sum_apply, Finset.sum_eq_single (e.symm (x i₀))]
  · simp
  · intro t _ ht
    have hne : x i₀ ≠ e t := fun h ↦ ht (by simpa using congr_arg e.symm h.symm)
    simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Tao's `k`-fold slice rank `\mathrm{SR}(f)` of a coordinate `k`-tensor `f` (L1834). -/
noncomputable def kSliceRank (K : Type*) [CommSemiring K] {k : ℕ} {I : Fin k → Type*}
    (f : (∀ j : Fin k, I j) → K) : ℕ :=
  sInf {r : ℕ | HasKSliceRankLe K f r}

lemma kSliceRank_def (K : Type*) [CommSemiring K] {k : ℕ} {I : Fin k → Type*}
    (f : (∀ j : Fin k, I j) → K) :
    kSliceRank K f = sInf {r : ℕ | HasKSliceRankLe K f r} := by
  rfl

theorem hasKSliceRankLe_kSliceRank {K : Type*} [CommSemiring K] {k : ℕ} (hk : 1 ≤ k)
    {I : Fin k → Type*} [∀ i, Finite (I i)] (f : (∀ j : Fin k, I j) → K) :
    HasKSliceRankLe K f (kSliceRank K f) := by
  have : Fintype (I ⟨0, hk⟩) := Fintype.ofFinite (I ⟨0, hk⟩)
  exact Nat.sInf_mem (s := {r : ℕ | HasKSliceRankLe K f r})
    ⟨Fintype.card (I ⟨0, hk⟩), hasKSliceRankLe_card ⟨0, hk⟩ f⟩

@[simp]
theorem kSliceRank_le_iff {K : Type*} [CommSemiring K] {k : ℕ} (hk : 1 ≤ k)
    {I : Fin k → Type*} [∀ i, Finite (I i)] {f : (∀ j : Fin k, I j) → K} {r : ℕ} :
    kSliceRank K f ≤ r ↔ HasKSliceRankLe K f r :=
  ⟨fun hle ↦ (hasKSliceRankLe_kSliceRank hk f).mono hk hle, fun hr ↦ Nat.sInf_le hr⟩

theorem kSliceRank_le_card {K : Type*} [CommSemiring K] {k : ℕ} {I : Fin k → Type*}
    (i₀ : Fin k) [Fintype (I i₀)] (f : (∀ j : Fin k, I j) → K) :
    kSliceRank K f ≤ Fintype.card (I i₀) :=
  Nat.sInf_le (hasKSliceRankLe_card i₀ f)

/-- For `k = 3`, `HasKSliceRankLe` coincides with `HasSliceRankLe` from
`PaperLib.Combinatorics.PolynomialMethod.MultilinearRank` (L1834). -/
theorem hasKSliceRankLe_three_iff {V K : Type*} [CommSemiring K] (T : V → V → V → K) (r : ℕ) :
    HasKSliceRankLe K (fun x : Fin 3 → V ↦ T (x 0) (x 1) (x 2)) r ↔ HasSliceRankLe T r := by
  classical
  constructor
  · rintro ⟨g, hg, hsum⟩
    choose idx u v hgv using hg
    let S₀ : Finset (Fin r) := Finset.univ.filter fun t ↦ idx t = 0
    let S₁ : Finset (Fin r) := Finset.univ.filter fun t ↦ idx t = 1
    let S₂ : Finset (Fin r) := Finset.univ.filter fun t ↦ idx t = 2
    have hpart : (Finset.univ : Finset (Fin r)) = S₀ ∪ (S₁ ∪ S₂) := by
      ext t; simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hidx : idx t = 0 ∨ idx t = 1 ∨ idx t = 2 := by
        obtain ⟨j, hj⟩ := idx t
        interval_cases j <;> simp [Fin.ext_iff]
      rcases hidx with h | h | h <;> simp [h]
    have hd012 : Disjoint S₀ (S₁ ∪ S₂) := Finset.disjoint_left.mpr fun t h0 h12 ↦ by
      have ht0 := (Finset.mem_filter.mp h0).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact (by decide : (0 : Fin 3) ≠ 1) (ht0.symm.trans (Finset.mem_filter.mp h1).2)
      · exact (by decide : (0 : Fin 3) ≠ 2) (ht0.symm.trans (Finset.mem_filter.mp h2).2)
    have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun t h1 h2 ↦
      (by decide : (1 : Fin 3) ≠ 2)
        ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard : S₀.card + S₁.card + S₂.card ≤ r := by
      have hc := congr_arg Finset.card hpart
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hd012,
        Finset.card_union_of_disjoint hd12] at hc
      omega
    let e₀ : Fin S₀.card ≃ S₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm
    let e₁ : Fin S₁.card ≃ S₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm
    let e₂ : Fin S₂.card ≃ S₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₂)).symm
    refine ⟨S₀.card, S₁.card, S₂.card, hcard,
      fun a x ↦ u (e₀ a).1 x,
      fun a y z ↦ v (e₀ a).1 (fun j ↦ if j.1 = 1 then y else z),
      fun b y ↦ u (e₁ b).1 y,
      fun b x z ↦ v (e₁ b).1 (fun j ↦ if j.1 = 0 then x else z),
      fun c z ↦ u (e₂ c).1 z,
      fun c x y ↦ v (e₂ c).1 (fun j ↦ if j.1 = 0 then x else y), fun x y z ↦ ?_⟩
    have hev : T x y z = ∑ t : Fin r, g t ![x, y, z] := by
      simpa [Finset.sum_apply] using congr_fun hsum ![x, y, z]
    rw [hev, hpart, Finset.sum_union hd012, Finset.sum_union hd12, ← add_assoc]
    congr 1
    · congr 1
      · rw [← Finset.sum_coe_sort S₀, ← e₀.sum_comp]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have ht : idx (e₀ a).1 = 0 := (Finset.mem_filter.mp (e₀ a).2).2
        rw [hgv (e₀ a).1 ![x, y, z], show ![x, y, z] (idx (e₀ a).1) = x by rw [ht]; rfl]
        congr 2; ext ⟨j, hj⟩; fin_cases j <;> simp [ht] at hj ⊢
      · rw [← Finset.sum_coe_sort S₁, ← e₁.sum_comp]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have ht : idx (e₁ b).1 = 1 := (Finset.mem_filter.mp (e₁ b).2).2
        rw [hgv (e₁ b).1 ![x, y, z], show ![x, y, z] (idx (e₁ b).1) = y by rw [ht]; rfl]
        congr 2; ext ⟨j, hj⟩; fin_cases j <;> simp [ht] at hj ⊢
    · rw [← Finset.sum_coe_sort S₂, ← e₂.sum_comp]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have ht : idx (e₂ c).1 = 2 := (Finset.mem_filter.mp (e₂ c).2).2
      rw [hgv (e₂ c).1 ![x, y, z], show ![x, y, z] (idx (e₂ c).1) = z by rw [ht]; rfl]
      congr 2; ext ⟨j, hj⟩; fin_cases j <;> simp [ht] at hj ⊢
  · rintro ⟨r₁, r₂, r₃, hle, f₁, g₁, f₂, g₂, f₃, g₃, hT⟩
    refine HasKSliceRankLe.mono (by decide) ?_ hle
    let g01 : Fin (r₁ + r₂) → (Fin 3 → V) → K :=
      Fin.addCases (fun a x ↦ f₁ a (x 0) * g₁ a (x 1) (x 2))
        (fun b x ↦ f₂ b (x 1) * g₂ b (x 0) (x 2))
    refine ⟨Fin.addCases g01 (fun c x ↦ f₃ c (x 2) * g₃ c (x 0) (x 1)), fun t ↦ ?_, ?_⟩
    · induction t using Fin.addCases with
      | left ab =>
        induction ab using Fin.addCases with
        | left a =>
          exact ⟨0, f₁ a, fun y ↦ g₁ a (y ⟨1, by decide⟩) (y ⟨2, by decide⟩), fun x ↦ by
            simp only [Fin.addCases_left, g01]⟩
        | right b =>
          exact ⟨1, f₂ b, fun y ↦ g₂ b (y ⟨0, by decide⟩) (y ⟨2, by decide⟩), fun x ↦ by
            simp only [Fin.addCases_left, Fin.addCases_right, g01]⟩
      | right c =>
        exact ⟨2, f₃ c, fun y ↦ g₃ c (y ⟨0, by decide⟩) (y ⟨1, by decide⟩), fun x ↦ by
          simp only [Fin.addCases_right]⟩
    · ext x
      simp only [Finset.sum_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
      dsimp only [g01]
      simp only [Fin.addCases_left, Fin.addCases_right]
      exact hT (x 0) (x 1) (x 2)

/-- For `k = 3`, `kSliceRank` equals `sliceRank` from
`PaperLib.Combinatorics.PolynomialMethod.MultilinearRank` (L1834). -/
theorem kSliceRank_three_eq_sliceRank {V K : Type*} [CommSemiring K] [Fintype V]
    (T : V → V → V → K) :
    kSliceRank K (fun x : Fin 3 → V ↦ T (x 0) (x 1) (x 2)) = sliceRank T := by
  refine le_antisymm ?_ ?_
  · rw [kSliceRank_le_iff (by decide), hasKSliceRankLe_three_iff]
    exact hasSliceRankLe_sliceRank T
  · rw [sliceRank_le_iff, ← hasKSliceRankLe_three_iff]
    exact hasKSliceRankLe_kSliceRank (by decide) _

/-- Monotonicity of `kSliceRank` under `CoordRestrictsTo` (`1 ≤ k`, L1838). -/
theorem kSliceRank_mono_of_coordRestrictsTo {K : Type*} [CommSemiring K] {k : ℕ} (hk : 1 ≤ k)
    {I' I : Fin k → Type*} [∀ i, Finite (I' i)] [∀ i, Finite (I i)]
    {f' : (∀ i, I' i) → K} {f : (∀ i, I i) → K} (h : CoordRestrictsTo K f' f) :
    kSliceRank K f' ≤ kSliceRank K f := by
  classical
  have : ∀ i, Fintype (I' i) := fun i ↦ Fintype.ofFinite (I' i)
  have : ∀ i, Fintype (I i) := fun i ↦ Fintype.ofFinite (I i)
  rw [kSliceRank_le_iff hk]
  obtain ⟨g, hg, hsum⟩ := hasKSliceRankLe_kSliceRank hk f
  rw [coordRestrictsTo_iff_exists_matrix] at h
  obtain ⟨M, hM⟩ := h
  refine ⟨fun t x ↦ ∑ y : ∀ i, I i, (∏ i : Fin k, M i (x i) (y i)) * g t y, fun t ↦ ?_, ?_⟩
  · obtain ⟨i₀, u, v, hgt⟩ := hg t
    refine ⟨i₀, fun xi ↦ ∑ yi : I i₀, M i₀ xi yi * u yi,
      fun xrest ↦ ∑ yrest : ∀ j : {j : Fin k // j ≠ i₀}, I j.1,
        (∏ j : {j : Fin k // j ≠ i₀}, M j.1 (xrest j) (yrest j)) * v yrest, fun x ↦ ?_⟩
    let eqv : (I i₀ × ∀ j : {j : Fin k // j ≠ i₀}, I j.1) ≃ ∀ j : Fin k, I j :=
      (Equiv.piSplitAt i₀ I).symm
    dsimp only
    rw [← eqv.sum_comp, Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun yi _ ↦ Finset.sum_congr rfl fun yrest _ ↦ ?_
    rw [hgt (eqv (yi, yrest))]
    have hi₀ : eqv (yi, yrest) i₀ = yi := by simp [eqv]
    have hrest : (fun j : {j : Fin k // j ≠ i₀} ↦ eqv (yi, yrest) j.1) = yrest := by
      ext j; simp [eqv, j.2]
    have hprod_split : (∏ j : Fin k, M j (x j) (eqv (yi, yrest) j)) =
        M i₀ (x i₀) yi * ∏ j : {j : Fin k // j ≠ i₀}, M j.1 (x j.1) (yrest j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀]
      congr 1
      rw [← Finset.prod_coe_sort (Finset.univ.erase i₀)]
      let esub : ↥(Finset.univ.erase i₀) ≃ {j : Fin k // j ≠ i₀} :=
        { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
          invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← esub.symm.prod_comp]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [esub, eqv, j.2]
    rw [hi₀, hrest, hprod_split]; ring
  · ext x
    conv_lhs => rw [hM x, hsum]
    simp_rw [Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm

private lemma exists_ker_mem_support_card_ge {V K : Type*} [Field K] [Fintype V] [DecidableEq K]
    (W : Submodule K (V → K)) :
    ∃ c ∈ W, Module.finrank K W ≤ Fintype.card {v : V // c v ≠ 0} := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ c ∈ W, (Finset.univ.filter fun v : V ↦ c v ≠ 0).card = m
  obtain ⟨c, hcW, hc_card⟩ :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card V)) ⟨0, W.zero_mem, by simp⟩
  have hc_max : ∀ c' ∈ W, (Finset.univ.filter fun v : V ↦ c' v ≠ 0).card ≤
      Nat.findGreatest P (Fintype.card V) := fun c' hc' ↦
    Nat.le_findGreatest ((Finset.card_filter_le _ _).trans_eq Finset.card_univ) ⟨c', hc', rfl⟩
  let S : Finset V := Finset.univ.filter fun v : V ↦ c v ≠ 0
  refine ⟨c, hcW, ?_⟩
  rw [show Fintype.card {v : V // c v ≠ 0} = S.card from
    (Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ by simp [S])).trans (Fintype.card_coe S)]
  by_contra hlt; push Not at hlt
  let ρ : W →ₗ[K] ({v // v ∈ S} → K) :=
    { toFun := fun w s ↦ w.1 s.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker_pos : 0 < Module.finrank K (LinearMap.ker ρ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ρ
    have h2 : Module.finrank K (LinearMap.range ρ) ≤ S.card :=
      (Submodule.finrank_le _).trans_eq <|
        (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_coe S)
    omega
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker ρ)
    (fun hb ↦ by rw [hb, finrank_bot] at hker_pos; omega)
  have hw0 : ∀ v ∈ S, w.1 v = 0 := fun v hv ↦ congr_fun hw_ker ⟨v, hv⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, w.1 v₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hw_ne (Subtype.ext (funext hall))
  have hv₀_not : v₀ ∉ S := fun hv₀S ↦ hv₀ (hw0 v₀ hv₀S)
  have hc_v₀ : c v₀ = 0 := by
    by_contra hne; exact hv₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  let S' : Finset V := Finset.univ.filter fun v : V ↦ (c + w.1) v ≠ 0
  have hsub : S ⊂ S' := (Finset.ssubset_iff_of_subset fun v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [hw0 v hv, (Finset.mem_filter.mp hv).2]⟩).mpr
    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc_v₀, hv₀]⟩, hv₀_not⟩
  have hcard_lt : S.card < S'.card := Finset.card_lt_card hsub
  have hcard_le : S'.card ≤ S.card := hc_card.symm ▸ hc_max (c + w.1) (W.add_mem hcW w.2)
  omega

private lemma matrix_rank_sum_vecMulVec_le {V K : Type*} [Field K] [Fintype V] {r : ℕ}
    (a b : Fin r → V → K) :
    (∑ t : Fin r, Matrix.vecMulVec (a t) (b t)).rank ≤ r := by
  have hadd : ∀ A B : Matrix V V K, (A + B).rank ≤ A.rank + B.rank := fun A B ↦ by
    rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
    have hmono := Submodule.finrank_mono (show LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
        LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin from by
      rintro _ ⟨v, rfl⟩; exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩)
    omega
  have hsum : ∀ (s : Finset (Fin r)),
      (∑ t ∈ s, Matrix.vecMulVec (a t) (b t)).rank ≤ s.card := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert t s ht ih =>
      rw [Finset.sum_insert ht, Finset.card_insert_of_notMem ht]
      exact (hadd _ _).trans ((Nat.add_le_add (Matrix.rank_vecMulVec_le _ _) ih).trans_eq
        (Nat.add_comm 1 _))
  simpa using hsum Finset.univ

/-- Tao's diagonal `k`-tensor slice-rank lemma (`2 ≤ k`, Tao 2016): any `k`-tensor on `V` nonzero
on the main diagonal and vanishing off the main diagonal has `kSliceRank` at least `|V|`. -/
theorem HasKSliceRankLe.diag_card_le {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) :
    ∀ {V : Type*} [Fintype V] {T : (Fin k → V) → K} {r : ℕ},
      (∀ v : V, T (fun _ ↦ v) ≠ 0) →
      (∀ x : Fin k → V, T x ≠ 0 → ∀ i j : Fin k, x i = x j) →
      HasKSliceRankLe K T r → Fintype.card V ≤ r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2 m]
  induction m with
  | zero =>
    intro V _ T r hdiag hoff ⟨g, hg, hsum⟩
    classical
    choose idx u v hgv using hg
    let a : Fin r → V → K := fun t x ↦ if idx t = 0 then u t x else v t (fun _ ↦ x)
    let b : Fin r → V → K := fun t y ↦ if idx t = 0 then v t (fun _ ↦ y) else u t y
    let M : Matrix V V K := Matrix.of fun x y ↦ T ![x, y]
    have hM_diag : M = Matrix.diagonal (fun x : V ↦ T (fun _ ↦ x)) := by
      ext x y
      simp only [M, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        rw [show (![x, x] : Fin 2 → V) = fun _ ↦ x by ext i; fin_cases i <;> rfl]; simp
      · simp only [hxy, ↓reduceIte]
        by_contra hne; exact hxy (hoff ![x, y] hne 0 1)
    have hM_rank : M.rank = Fintype.card V := by
      rw [hM_diag, Matrix.rank_diagonal]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv hdiag)
    have hM_eq : M = ∑ t : Fin r, Matrix.vecMulVec (a t) (b t) := by
      ext x y
      simp only [M, Matrix.of_apply, hsum, Finset.sum_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h2 : idx t = 0 ∨ idx t = 1 := by
        obtain ⟨j, hj⟩ := idx t; interval_cases j <;> simp
      rcases h2 with ht | ht
      · rw [hgv t ![x, y], show ![x, y] (idx t) = x by rw [ht]; rfl]
        simp only [a, b, ht, ↓reduceIte]
        congr 2; ext ⟨j, hj⟩; fin_cases j <;> simp [ht] at hj ⊢
      · rw [hgv t ![x, y], show ![x, y] (idx t) = y by rw [ht]; rfl]
        simp only [a, b, ht, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, mul_comm]
        congr 2; ext ⟨j, hj⟩; fin_cases j <;> simp [ht] at hj ⊢
    rw [← hM_rank, hM_eq]
    exact matrix_rank_sum_vecMulVec_le a b
  | succ m ih =>
    intro V _ T r hdiag hoff ⟨g, hg, hsum⟩
    classical
    choose idx u v hgv using hg
    let S₀ : Finset (Fin r) := Finset.univ.filter fun t ↦ idx t = 0
    let S' : Finset (Fin r) := Finset.univ.filter fun t ↦ idx t ≠ 0
    have hunion : (Finset.univ : Finset (Fin r)) = S₀ ∪ S' := by
      ext t; by_cases h : idx t = 0 <;> simp [S₀, S', h]
    have hdisj : Disjoint S₀ S' := Finset.disjoint_left.mpr fun t h0 h1 ↦
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
    have hrcard : S₀.card + S'.card = r := by
      have hc := congr_arg Finset.card hunion
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj] at hc
      exact hc.symm
    let Φ : (V → K) →ₗ[K] (S₀ → K) :=
      { toFun := fun c t ↦ ∑ v₀ : V, c v₀ * u t.1 v₀
        map_add' := fun _ _ ↦ by ext t; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext t; simp [mul_assoc, ← Finset.mul_sum] }
    have hrn : Fintype.card V ≤ S₀.card + Module.finrank K (LinearMap.ker Φ) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker Φ
      have hdom : Module.finrank K (V → K) = Fintype.card V := Module.finrank_fintype_fun_eq_card K
      have hcod : Module.finrank K (LinearMap.range Φ) ≤ S₀.card :=
        (Submodule.finrank_le _).trans_eq <|
          (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_coe S₀)
      omega
    obtain ⟨c, hc_ker, hker_le⟩ := exists_ker_mem_support_card_ge (LinearMap.ker Φ)
    let W := {v : V // c v ≠ 0}
    let T' : (Fin (m + 2) → W) → K :=
      fun y ↦ ∑ v₀ : V, c v₀ * T (Fin.cons v₀ (fun j ↦ (y j).1))
    have hT'_diag : ∀ w : W, T' (fun _ ↦ w) ≠ 0 := fun w ↦ by
      dsimp only [T']
      rw [Finset.sum_eq_single w.1]
      · have hc_eq : (Fin.cons w.1 (fun _ : Fin (m + 2) ↦ w.1)) = fun _ ↦ w.1 := by
          ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
        rw [hc_eq]
        exact mul_ne_zero w.2 (hdiag w.1)
      · intro v₀ _ hv₀
        have h0 : T (Fin.cons v₀ (fun _ : Fin (m + 2) ↦ w.1)) = 0 := by
          by_contra hne
          exact hv₀ (hoff _ hne 0 1)
        rw [h0, mul_zero]
      · intro hw; exact False.elim (hw (Finset.mem_univ w.1))
    have hT'_off : ∀ y : Fin (m + 2) → W, T' y ≠ 0 → ∀ i j : Fin (m + 2), y i = y j := by
      intro y hy i j
      obtain ⟨v₀, _, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      have hT_ne : T (Fin.cons v₀ (fun l ↦ (y l).1)) ≠ 0 := right_ne_zero_of_mul hv₀
      exact Subtype.ext (hoff _ hT_ne i.succ j.succ)
    let eS' : Fin S'.card ≃ S' := (Fintype.equivFinOfCardEq (Fintype.card_coe S')).symm
    have hT'_sr : HasKSliceRankLe K T' S'.card := by
      refine ⟨fun a y ↦ ∑ v₀ : V, c v₀ * g (eS' a).1 (Fin.cons v₀ (fun l ↦ (y l).1)),
        fun a ↦ ?_, ?_⟩
      · set t := (eS' a).1
        have ht_ne : idx t ≠ 0 := (Finset.mem_filter.mp (eS' a).2).2
        obtain ⟨j₀, hj₀⟩ := Fin.eq_succ_of_ne_zero ht_ne
        refine ⟨j₀, fun w ↦ u t w.1,
          fun yrest ↦ ∑ v₀ : V, c v₀ * v t (fun l ↦
            Fin.cases v₀ (fun q ↦ if hq : q = j₀ then v₀ else (yrest ⟨q, hq⟩).1) l.1),
          fun y ↦ ?_⟩
        dsimp only
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
        have hidx : (Fin.cons v₀ (fun l ↦ (y l).1) : Fin (m + 3) → V) (idx t) = (y j₀).1 := by
          rw [hj₀]; rfl
        rw [hgv t (Fin.cons v₀ (fun l ↦ (y l).1)), hidx, mul_left_comm]
        refine congr_arg (u t (y j₀).1 * ·)
          (congr_arg (c v₀ * ·) (congr_arg (v t) (funext fun ⟨l, hl⟩ ↦ ?_)))
        induction l using Fin.cases with
        | zero => rfl
        | succ q =>
          have hq : q ≠ j₀ := fun h ↦ hl (by rw [hj₀, h])
          simp [hq]
      · ext y
        rw [Finset.sum_apply,
          eS'.sum_comp (fun x : S' ↦ ∑ v₀ : V, c v₀ * g x.1 (Fin.cons v₀ (fun l ↦ (y l).1)))]
        dsimp only [T']
        simp_rw [hsum, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm, hunion, Finset.sum_union hdisj]
        have hzero : (∑ t ∈ S₀, ∑ v₀ : V, c v₀ * g t (Fin.cons v₀ (fun l ↦ (y l).1))) = 0 := by
          refine Finset.sum_eq_zero fun t htS₀ ↦ ?_
          have ht0 : idx t = 0 := (Finset.mem_filter.mp htS₀).2
          have hrest : ∀ v₀ : V,
              (fun l : {l : Fin (m + 3) // l ≠ idx t} ↦
                (Fin.cons (α := fun _ ↦ V) v₀ (fun q ↦ (y q).1)) l.1) =
              fun l : {l : Fin (m + 3) // l ≠ idx t} ↦
                (y (l.1.pred (ht0 ▸ l.2))).1 := fun v₀ ↦ by
            ext ⟨l, hl⟩
            obtain ⟨q, rfl⟩ := Fin.eq_succ_of_ne_zero (ht0 ▸ hl)
            rfl
          have hfac : ∀ v₀ : V,
              c v₀ * g t (Fin.cons v₀ (fun q ↦ (y q).1)) =
              (c v₀ * u t v₀) *
                v t (fun l : {l : Fin (m + 3) // l ≠ idx t} ↦
                  (y (l.1.pred (ht0 ▸ l.2))).1) := fun v₀ ↦ by
            have hidx0 : (Fin.cons v₀ (fun q ↦ (y q).1) : Fin (m + 3) → V) (idx t) = v₀ := by
              rw [ht0]; rfl
            rw [hgv t _, hidx0, hrest v₀, mul_assoc]
          simp_rw [hfac, ← Finset.sum_mul]
          have hker_val := congr_fun hc_ker ⟨t, htS₀⟩
          change (∑ v₀ : V, c v₀ * u t v₀) = 0 at hker_val
          rw [hker_val, zero_mul]
        rw [hzero, zero_add, ← Finset.sum_coe_sort S']
    have ih_card : Fintype.card {v : V // c v ≠ 0} ≤ S'.card := by
      convert ih (by omega) hT'_diag hT'_off hT'_sr
    omega

/-- Normalization `kSliceRank K (unitArray K k r) = r` (`2 ≤ k`, L1838). -/
@[simp]
theorem kSliceRank_unitArray (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    kSliceRank K (unitArray K k r) = r := by
  refine le_antisymm ?_ ?_
  · exact (kSliceRank_le_card ⟨0, by omega⟩ (unitArray K k r)).trans_eq (Fintype.card_fin r)
  · suffices Fintype.card (Fin r) ≤ kSliceRank K (unitArray K k r) by simpa using this
    refine HasKSliceRankLe.diag_card_le hk (fun a ↦ ?_) (fun x hx i j ↦ ?_)
      (hasKSliceRankLe_kSliceRank (by omega : 1 ≤ k) (unitArray K k r))
    · simp
    · by_contra hne
      have hnc : ¬ ∃ a : Fin r, x = fun _ ↦ a := fun ⟨a, ha⟩ ↦ hne (by rw [ha])
      simp [unitArray_of_not_const K hnc] at hx

/-- `arraySubrank K f ≤ kSliceRank K f` (`2 ≤ k`, L1838). -/
theorem arraySubrank_le_kSliceRank {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    {I : Fin k → Type*} [∀ i, Finite (I i)] (f : (∀ i, I i) → K) :
    arraySubrank K f ≤ kSliceRank K f :=
  (kSliceRank_unitArray K hk _).symm.le.trans
    (kSliceRank_mono_of_coordRestrictsTo (by omega) ((le_arraySubrank_iff hk).mp le_rfl))

/-- Asymptotic slice rank `\tilde{\mathrm{SR}}(f) = \limsup_{n \to \infty}
\mathrm{SR}(f^{\otimes n})^{1/n}` of a coordinate `k`-tensor `f` (L1836). -/
noncomputable def asympSliceRank (K : Type*) [CommSemiring K] {k : ℕ} {V : Type*}
    (f : (Fin k → V) → K) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (kSliceRank K (tensorPow f n) : ℝ) ^ (1 / (n : ℝ))) Filter.atTop

lemma asympSliceRank_def (K : Type*) [CommSemiring K] {k : ℕ} {V : Type*}
    (f : (Fin k → V) → K) :
    asympSliceRank K f =
      Filter.limsup (fun n : ℕ ↦ (kSliceRank K (tensorPow f n) : ℝ) ^ (1 / (n : ℝ)))
        Filter.atTop := by rfl

/-- Asymptotic subrank is bounded above by asymptotic slice rank:
`\tilde{Q}(f) \le \tilde{\mathrm{SR}}(f)` (`2 ≤ k`, L1838). -/
theorem asympSubrank_le_asympSliceRank {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    {V : Type*} [Finite V] (f : (Fin k → V) → K) :
    asympSubrank K f ≤ asympSliceRank K f := by
  cases nonempty_fintype V
  have ht := tendsto_arraySubrank_tensorPow_rpow K hk f
  have hle : (fun n : ℕ ↦ (arraySubrank K (tensorPow f n) : ℝ) ^ (1 / (n : ℝ))) ≤ᶠ[atTop]
      (fun n : ℕ ↦ (kSliceRank K (tensorPow f n) : ℝ) ^ (1 / (n : ℝ))) :=
    Eventually.of_forall fun n ↦ Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (arraySubrank_le_kSliceRank hk _)) (by positivity)
  have hbdd : atTop.IsBoundedUnder (· ≤ ·)
      (fun n : ℕ ↦ (kSliceRank K (tensorPow f n) : ℝ) ^ (1 / (n : ℝ))) :=
    ⟨(Fintype.card V : ℝ), (eventually_ge_atTop 1).mono fun n hn ↦
      nat_rpow_one_div_le_of_le_pow hn
        ((kSliceRank_le_card ⟨0, by omega⟩ (tensorPow f n)).trans (by simp))⟩
  rw [asympSliceRank_def, ← ht.limsup_eq]
  exact Filter.limsup_le_limsup hle ht.isCoboundedUnder_le hbdd

end Papers.arxiv_2111_08262
