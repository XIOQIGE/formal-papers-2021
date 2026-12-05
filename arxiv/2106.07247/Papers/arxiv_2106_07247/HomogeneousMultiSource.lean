module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Marwen Zorgui, Zhiying
   Wang, "Age of Information for Multiple-Source Multiple-Server Networks", arXiv:2106.07247
   (v1), https://arxiv.org/abs/2106.07247. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import «Papers».arxiv_2106_07247.StochasticHybridSystem
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
/-!
# Multiple-Source Multiple-Server Homogeneous Networks
Stochastic Hybrid System (SHS) analysis and recursive average Age of Information (AoI) for an
`m`-source, `n`-server homogeneous LCFS network from Section III-B of Alireza Javani, Marwen
Zorgui, and Zhiying Wang, *Age of Information for Multiple-Source Multiple-Server Networks*
(`arXiv:2106.07247v1`), under standard Lean axioms.
## Main declarations
* `Papers.arxiv_2106_07247.multiSourceTotalRate`, `multiSourceOtherRate`, `homoMultiSHS`,
  `IsHomoMultiSHSSolution`, `homoMultiC`, `homoMultiD`, `homoMultiV1`, `homoMultiA`, `homoMultiB`,
  `homoMultiNextV`, `homoMultiV`, `homoMultiAoI`, `homoMulti_theorem2`, `homoMulti_average_aoi_eq`,
  `homoMulti_trajectory_average_aoi_eq`.
## Source correspondence
* Section III-B, Cases I-III, Eqs. (13)-(40), Algorithm 1, and Theorem 2
  (`\label{thm:homo_general}`, lines 555-800).
## Formalization Notes
* Algorithm 1 Part 2 (lines 603-606) omits `\lambda^{(1)}`, starts at `l = 2` instead of `j`, and
  omits `-\sum_{r=1}^{j-1} v_r` (`j > 2`), whereas Eq. (35) derives `homoMultiA`, `homoMultiB`; see
  `homoMultiAlg1Literal_ne_shsSolution_n3`, `homoMultiAlg1ZeroInit_ne_shsSolution_n3`, and
  `homoMultiAlg1Literal_j2_ne_shsSolution_n3`.
-/
public section
open scoped BigOperators
open Finset
namespace Papers.arxiv_2106_07247
/-- Total arrival rate `\sum_i \lambda^{(i)}` across all `m` sources at a single server. -/
def multiSourceTotalRate {m : ℕ} (lam : Fin m → ℝ) : ℝ := ∑ i : Fin m, lam i
@[simp] theorem multiSourceTotalRate_def {m : ℕ} (lam : Fin m → ℝ) :
    multiSourceTotalRate lam = ∑ i : Fin m, lam i := by unfold multiSourceTotalRate; rfl
/-- Server total arrival rate on `mkHomogeneousNetwork m n lam μ` equals `multiSourceTotalRate`. -/
theorem serverTotalArrivalRate_mkHomogeneousNetwork_eq_multiSourceTotalRate (m n : ℕ)
    (lam : Fin m → ℝ) (μ : ℝ) (j : Fin n) :
    (mkHomogeneousNetwork m n lam μ).serverTotalArrivalRate j = multiSourceTotalRate lam := by
  rw [serverTotalArrivalRate_mkHomogeneousNetwork, multiSourceTotalRate_def]
/-- Complementary arrival rate `\overline{\lambda^{(i)}} = \sum_{i' \ne i} \lambda^{(i')}`. -/
def multiSourceOtherRate {m : ℕ} (lam : Fin m → ℝ) (i : Fin m) : ℝ := otherSourceArrivalRate lam i
@[simp] theorem multiSourceOtherRate_eq_otherSourceArrivalRate {m : ℕ} (lam : Fin m → ℝ)
    (i : Fin m) : multiSourceOtherRate lam i = otherSourceArrivalRate lam i := by
  unfold multiSourceOtherRate; rfl
/-- Arrival rate of source `i` plus `multiSourceOtherRate lam i` equals `multiSourceTotalRate`. -/
theorem add_multiSourceOtherRate {m : ℕ} (lam : Fin m → ℝ) (i : Fin m) :
    lam i + multiSourceOtherRate lam i = multiSourceTotalRate lam := by
  rw [multiSourceOtherRate_eq_otherSourceArrivalRate, multiSourceTotalRate_def]
  linarith [otherSourceArrivalRate_add_self lam i]
/-- Strict positivity of `\overline{\lambda^{(i)}}` when `m \ge 2` and all rates are positive. -/
theorem multiSourceOtherRate_pos {m : ℕ} (hm : 2 ≤ m) {lam : Fin m → ℝ} (hlam : ∀ j, 0 < lam j)
    (i : Fin m) : 0 < multiSourceOtherRate lam i := otherSourceArrivalRate_pos hm hlam i
/-- Tracked-source arrival map at virtual server `l + 1` (rate `\lambda^{(1)}`). -/
def homoMultiSourceArrivalMap (n : ℕ) (l : Fin n) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  if (k : ℕ) = 0 then x 0 else if (k : ℕ) = 1 then 0
  else if (k : ℕ) ≤ (l : ℕ) + 1 then x ⟨(k : ℕ) - 1, by omega⟩ else x k
/-- Row-vector reset matrix `A_l` (`l : Fin n`) for a tracked-source arrival at server `l + 1`. -/
def homoMultiSourceArrivalMatrix (n : ℕ) (l : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r c ↦ homoMultiSourceArrivalMap n l (Pi.single r 1) c
@[simp] theorem vecMul_homoMultiSourceArrivalMatrix (n : ℕ) (l : Fin n) (x : Fin (n + 1) → ℝ) :
    Matrix.vecMul x (homoMultiSourceArrivalMatrix n l) = homoMultiSourceArrivalMap n l x := by
  ext c; simp only [Matrix.vecMul, dotProduct, homoMultiSourceArrivalMatrix,
    homoMultiSourceArrivalMap, Matrix.of_apply, Pi.single_apply]; split_ifs <;> simp
/-- Untracked-source arrival map at server `l' = l + 1` (rate `\overline{\lambda^{(1)}}`). -/
def homoMultiOtherArrivalMap (n : ℕ) (l : Fin n) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  if (k : ℕ) ≤ (l : ℕ) then x k else if _ : (k : ℕ) < n then x ⟨(k : ℕ) + 1, by omega⟩ else x 0
/-- Row-vector reset matrix `A_{n+l}` (`l : Fin n`) for an untracked-source arrival. -/
def homoMultiOtherArrivalMatrix (n : ℕ) (l : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r c ↦ homoMultiOtherArrivalMap n l (Pi.single r 1) c
@[simp] theorem vecMul_homoMultiOtherArrivalMatrix (n : ℕ) (l : Fin n) (x : Fin (n + 1) → ℝ) :
    Matrix.vecMul x (homoMultiOtherArrivalMatrix n l) = homoMultiOtherArrivalMap n l x := by
  ext c; simp only [Matrix.vecMul, dotProduct, homoMultiOtherArrivalMatrix,
    homoMultiOtherArrivalMap, Matrix.of_apply, Pi.single_apply]; split_ifs <;> simp
/-- Service-completion transition map from virtual server `h = l + 1` (rate `\mu`). -/
def homoMultiDeliveryMap (n : ℕ) (l : Fin n) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  if (k : ℕ) = 0 then x l.succ else if (k : ℕ) ≤ (l : ℕ) then x k else x l.succ
/-- Row-vector reset matrix `A_{2n+l}` (`l : Fin n`) for service completion at server `l + 1`. -/
def homoMultiDeliveryMatrix (n : ℕ) (l : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r c ↦ homoMultiDeliveryMap n l (Pi.single r 1) c
@[simp] theorem vecMul_homoMultiDeliveryMatrix (n : ℕ) (l : Fin n) (x : Fin (n + 1) → ℝ) :
    Matrix.vecMul x (homoMultiDeliveryMatrix n l) = homoMultiDeliveryMap n l x := by
  ext c; simp only [Matrix.vecMul, dotProduct, homoMultiDeliveryMatrix, homoMultiDeliveryMap,
    Matrix.of_apply, Pi.single_apply]; split_ifs <;> simp
/-- Reduced single-state SHS (`Q = Unit`) with `3n` transitions (`Fin n ⊕ Fin n ⊕ Fin n`). -/
def homoMultiSHS (n : ℕ) (lam₁ lamBar μ : ℝ) : SHS n Unit (Fin n ⊕ Fin n ⊕ Fin n) where
  src _ := (); dst _ := (); b _ _ := 1
  rate := Sum.elim (fun _ ↦ lam₁) (Sum.elim (fun _ ↦ lamBar) (fun _ ↦ μ))
  A := Sum.elim (homoMultiSourceArrivalMatrix n)
    (Sum.elim (homoMultiOtherArrivalMatrix n) (homoMultiDeliveryMatrix n))
/-- The trivial distribution `\pi_0 = 1` on `Unit` is stationary for `homoMultiSHS`. -/
theorem isStationaryDist_homoMultiSHS (n : ℕ) (lam₁ lamBar μ : ℝ) :
    (homoMultiSHS n lam₁ lamBar μ).IsStationaryDist (fun _ ↦ 1) := SHS.isStationaryDist_unit _
/-- Non-negativity of all transition rates of `homoMultiSHS` under non-negative rates. -/
theorem homoMultiSHS_rate_nonneg (n : ℕ) {lam₁ lamBar μ : ℝ} (hlam₁ : 0 ≤ lam₁) (hBar : 0 ≤ lamBar)
    (hμ : 0 ≤ μ) (l : Fin n ⊕ Fin n ⊕ Fin n) : 0 ≤ (homoMultiSHS n lam₁ lamBar μ).rate l := by
  rcases l with l | l | l <;> simp [homoMultiSHS, hlam₁, hBar, hμ]
/-- Entrywise non-negativity of all reset matrices of `homoMultiSHS`. -/
theorem homoMultiSHS_A_nonneg (n : ℕ) (lam₁ lamBar μ : ℝ) (l : Fin n ⊕ Fin n ⊕ Fin n)
    (r c : Fin (n + 1)) : 0 ≤ (homoMultiSHS n lam₁ lamBar μ).A l r c := by
  have hs : ∀ s : Fin (n + 1), 0 ≤ (Pi.single r (1 : ℝ) : Fin (n + 1) → ℝ) s := fun s ↦ by
    simp only [Pi.single_apply]; split_ifs <;> norm_num
  rcases l with l | l | l <;> simp only [homoMultiSHS, Sum.elim_inl, Sum.elim_inr,
    homoMultiSourceArrivalMatrix, homoMultiOtherArrivalMatrix, homoMultiDeliveryMatrix,
    homoMultiSourceArrivalMap, homoMultiOtherArrivalMap, homoMultiDeliveryMap, Matrix.of_apply] <;>
    split_ifs <;> first | exact hs _ | exact le_rfl
/-- Strictly positive steady-state drift forcing `(homoMultiSHS n lam₁ lamBar μ).b q i * 1 > 0`. -/
theorem homoMultiSHS_b_mul_one_pos (n : ℕ) (lam₁ lamBar μ : ℝ) (q : Unit) (i : Fin (n + 1)) :
    0 < (homoMultiSHS n lam₁ lamBar μ).b q i * (1 : ℝ) := by simp [homoMultiSHS]
private abbrev shsRow (n : ℕ) (lam₁ lamBar μ : ℝ) (v : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : Prop :=
  ((n : ℝ) * lam₁ + (n : ℝ) * lamBar + (n : ℝ) * μ) * v k = 1 + lam₁ * ∑ l,
    homoMultiSourceArrivalMap n l v k + lamBar * ∑ l, homoMultiOtherArrivalMap n l v k +
    μ * ∑ l, homoMultiDeliveryMap n l v k
/-- Steady-state SHS linear system for the `(n + 1)`-dimensional age vector `\mathbf{v}`. -/
def IsHomoMultiSHSSolution (n : ℕ) (lam₁ lamBar μ : ℝ) (v : Fin (n + 1) → ℝ) : Prop :=
  ∀ k, shsRow n lam₁ lamBar μ v k
/-- Unfolded characterization of `IsHomoMultiSHSSolution`. -/
theorem isHomoMultiSHSSolution_def (n : ℕ) (lam₁ lamBar μ : ℝ) (v : Fin (n + 1) → ℝ) :
    IsHomoMultiSHSSolution n lam₁ lamBar μ v ↔ ∀ k, ((n : ℝ) * lam₁ + (n : ℝ) * lamBar +
      (n : ℝ) * μ) * v k = 1 + lam₁ * ∑ l, homoMultiSourceArrivalMap n l v k +
      lamBar * ∑ l, homoMultiOtherArrivalMap n l v k + μ * ∑ l, homoMultiDeliveryMap n l v k := by
  unfold IsHomoMultiSHSSolution shsRow; rfl
/-- Equivalence between Yates's SHS balance on `homoMultiSHS` and `IsHomoMultiSHSSolution`. -/
theorem isYatesBalance_homoMultiSHS_iff (n : ℕ) (lam₁ lamBar μ : ℝ) (v : Fin (n + 1) → ℝ) :
    (homoMultiSHS n lam₁ lamBar μ).IsYatesBalance (fun _ ↦ 1) (fun _ ↦ v) ↔
      IsHomoMultiSHSSolution n lam₁ lamBar μ v := by
  rw [SHS.isYatesBalance_def, Unique.forall_iff, SHS.outgoing_eq_univ_of_subsingleton,
    SHS.incoming_eq_univ_of_subsingleton, isHomoMultiSHSSolution_def]
  refine forall_congr' fun k ↦ ?_; simp only [homoMultiSHS, mul_one, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    vecMul_homoMultiSourceArrivalMatrix, vecMul_homoMultiOtherArrivalMatrix,
    vecMul_homoMultiDeliveryMatrix, ← mul_sum]; constructor <;> intro h <;> linarith
/-- Natural-number index extension of `\mathbf{v}` with boundary convention `v_{n+1} = v_0`. -/
def homoMultiVExt {n : ℕ} (v : Fin (n + 1) → ℝ) (i : ℕ) : ℝ :=
  if hi : i ≤ n then v ⟨i, Nat.lt_succ_of_le hi⟩ else v 0
@[simp] theorem homoMultiVExt_coe {n : ℕ} (v : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    homoMultiVExt v (k : ℕ) = v k := by unfold homoMultiVExt; simp [Nat.le_of_lt_succ k.2]
/-- Evaluation of `homoMultiVExt` on indices `i \le n`. -/
theorem homoMultiVExt_of_le {n : ℕ} (v : Fin (n + 1) → ℝ) {i : ℕ} (hi : i ≤ n) :
    homoMultiVExt v i = v ⟨i, Nat.lt_succ_of_le hi⟩ := by unfold homoMultiVExt; simp [hi]
@[simp] theorem homoMultiVExt_succ_self {n : ℕ} (v : Fin (n + 1) → ℝ) :
    homoMultiVExt v (n + 1) = v 0 := by unfold homoMultiVExt; simp
/-- Adjacent difference sequence `w_k = v_k - v_{k-1}` with `v_{n+1} = v_0`. -/
def homoMultiW {n : ℕ} (v : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  homoMultiVExt v k - homoMultiVExt v (k - 1)
private theorem sum_fin_ite (n c : ℕ) (hc : c ≤ n) (A : ℝ) (f : ℕ → ℝ) :
    (∑ l : Fin n, if c ≤ (l : ℕ) then A else f (l : ℕ)) =
      (∑ l ∈ range c, f l) + ((n - c : ℕ) : ℝ) * A := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ if c ≤ l then A else f l)]; induction n with
  | zero => obtain rfl : c = 0 := Nat.eq_zero_of_le_zero hc; simp
  | succ n ih =>
    rcases Nat.of_le_succ hc with hcn | rfl
    · rw [sum_range_succ, ih hcn]; simp [hcn, Nat.succ_sub hcn]; ring
    · simpa using sum_congr rfl fun l hl ↦ by simp [Nat.le_of_lt_succ (mem_range.mp hl)]
private theorem sum_range_succ_eq_sum_Ico (m : ℕ) (g : ℕ → ℝ) :
    (∑ l ∈ range m, g (l + 1)) = ∑ j ∈ Ico 1 (m + 1), g j := by
  induction m with | zero => simp | succ m ih =>
    rw [sum_range_succ, ih, sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m))]
private theorem sum_otherArrival (n : ℕ) (v : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    (∑ l : Fin n, homoMultiOtherArrivalMap n l v k) =
      ((k : ℕ) : ℝ) * homoMultiVExt v ((k : ℕ) + 1) + ((n - (k : ℕ) : ℕ) : ℝ) * v k := by
  simp_rw [show ∀ l : Fin n, homoMultiOtherArrivalMap n l v k = if (k : ℕ) ≤ (l : ℕ) then v k else
      homoMultiVExt v ((k : ℕ) + 1) from fun l ↦ by
    unfold homoMultiOtherArrivalMap homoMultiVExt; by_cases h1 : (k : ℕ) ≤ (l : ℕ) <;> [simp [h1];
      by_cases h2 : (k : ℕ) < n <;> simp [h1, h2, show ((k : ℕ) + 1 ≤ n) ↔ (k : ℕ) < n by omega]]]
  rw [sum_fin_ite n k (by omega) (v k) fun _ ↦ homoMultiVExt v ((k : ℕ) + 1)]; simp [nsmul_eq_mul]
private theorem sum_delivery_pos (n : ℕ) (v : Fin (n + 1) → ℝ) (k : Fin (n + 1))
    (hk1 : 1 ≤ (k : ℕ)) : (∑ l : Fin n, homoMultiDeliveryMap n l v k) =
      (∑ j ∈ Ico 1 (k : ℕ), homoMultiVExt v j) + ((n + 1 - (k : ℕ) : ℕ) : ℝ) * v k := by
  simp_rw [show ∀ l : Fin n, homoMultiDeliveryMap n l v k =
      if (k : ℕ) - 1 ≤ (l : ℕ) then v k else homoMultiVExt v ((l : ℕ) + 1) from fun l ↦ by
    have hk0 : (k : ℕ) ≠ 0 := by omega
    unfold homoMultiDeliveryMap; by_cases h1 : (k : ℕ) ≤ (l : ℕ)
    · simp [hk0, h1, show (k : ℕ) - 1 ≤ (l : ℕ) by omega]
    · by_cases h2 : (k : ℕ) - 1 ≤ (l : ℕ) <;> simp only [hk0, h1, h2, ↓reduceIte]
      exacts [congrArg v (Fin.ext (by simp only [Fin.val_succ]; omega)),
        (homoMultiVExt_of_le v l.2).symm]]
  rw [sum_fin_ite n ((k : ℕ) - 1) (by have := k.2; omega) (v k) (fun m ↦ homoMultiVExt v (m + 1)),
    sum_range_succ_eq_sum_Ico ((k : ℕ) - 1) (homoMultiVExt v), (by omega : (k : ℕ) - 1 + 1 = k),
    (by have := k.2; omega : n - ((k : ℕ) - 1) = n + 1 - (k : ℕ))]
private theorem shsRow_ge_two_iff (n : ℕ) (lam₁ lamBar μ : ℝ) (v : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) (hk2 : 2 ≤ (k : ℕ)) : shsRow n lam₁ lamBar μ v k ↔
      ((((n + 1 - (k : ℕ) : ℕ) : ℝ) * lam₁ + ((k : ℕ) : ℝ) * lamBar +
          (((k : ℕ) - 1 : ℕ) : ℝ) * μ) * v k =
        1 + ((n + 1 - (k : ℕ) : ℕ) : ℝ) * lam₁ * homoMultiVExt v ((k : ℕ) - 1) +
          ((k : ℕ) : ℝ) * lamBar * homoMultiVExt v ((k : ℕ) + 1) +
          μ * ∑ j ∈ Ico 1 (k : ℕ), homoMultiVExt v j) := by
  have hkn : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.2; unfold shsRow
  simp_rw [show ∀ l : Fin n, homoMultiSourceArrivalMap n l v k =
      if (k : ℕ) - 1 ≤ (l : ℕ) then homoMultiVExt v ((k : ℕ) - 1) else v k from fun l ↦ by
    unfold homoMultiSourceArrivalMap; rw [homoMultiVExt_of_le v (by omega : (k : ℕ) - 1 ≤ n)]
    by_cases h : (k : ℕ) - 1 ≤ (l : ℕ) <;> simp [show (k : ℕ) ≠ 0 by omega,
      show (k : ℕ) ≠ 1 by omega, h, show ((k : ℕ) ≤ (l : ℕ) + 1) ↔ (k : ℕ) - 1 ≤ (l : ℕ) by omega]]
  rw [sum_fin_ite n ((k : ℕ) - 1) (by omega) (homoMultiVExt v ((k : ℕ) - 1)) (fun _ ↦ v k),
    (by omega : n - ((k : ℕ) - 1) = n + 1 - (k : ℕ)), sum_const, card_range, nsmul_eq_mul,
    sum_otherArrival, sum_delivery_pos _ _ _ (by omega)]
  have h1 : (((k : ℕ) - 1 : ℕ) : ℝ) + ((n + 1 - (k : ℕ) : ℕ) : ℝ) = n := by exact_mod_cast by omega
  have h2 : ((k : ℕ) : ℝ) + ((n - (k : ℕ) : ℕ) : ℝ) = n := by exact_mod_cast by omega
  constructor <;> intro h <;> [linear_combination h + (lam₁ * v k + μ * v k) * h1 +
    (lamBar * v k) * h2; linear_combination h - (lam₁ * v k + μ * v k) * h1 - (lamBar * v k) * h2]
/-- Equivalence between `IsHomoMultiSHSSolution` and the reduced componentwise equations. -/
theorem isHomoMultiSHSSolution_iff_reduced {n : ℕ} (hn : 1 ≤ n) (lam₁ lamBar μ : ℝ)
    (v : Fin (n + 1) → ℝ) : IsHomoMultiSHSSolution n lam₁ lamBar μ v ↔
      ((n : ℝ) * μ * v 0 = 1 + μ * ∑ l : Fin n, v l.succ) ∧
      ((lamBar + (n : ℝ) * lam₁) * homoMultiVExt v 1 = 1 + lamBar * homoMultiVExt v 2) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ n → (((n + 1 - i : ℕ) : ℝ) * lam₁ + (i : ℝ) * lamBar +
          ((i - 1 : ℕ) : ℝ) * μ) * homoMultiVExt v i = 1 + ((n + 1 - i : ℕ) : ℝ) * lam₁ *
          homoMultiVExt v (i - 1) + (i : ℝ) * lamBar * homoMultiVExt v (i + 1) +
          μ * ∑ j ∈ Ico 1 i, homoMultiVExt v j) := by
  have h0_iff : shsRow n lam₁ lamBar μ v 0 ↔ (n : ℝ) * μ * v 0 = 1 + μ * ∑ l : Fin n, v l.succ := by
    unfold shsRow; simp only [homoMultiSourceArrivalMap, homoMultiOtherArrivalMap,
      homoMultiDeliveryMap, Fin.val_zero, ↓reduceIte, zero_le, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]; constructor <;> intro h <;> linarith
  have h1_iff : ∀ k : Fin (n + 1), (k : ℕ) = 1 → (shsRow n lam₁ lamBar μ v k ↔
      (lamBar + (n : ℝ) * lam₁) * homoMultiVExt v 1 = 1 + lamBar * homoMultiVExt v 2) := by
    intro k hk; unfold shsRow; rw [sum_eq_zero fun l _ ↦ by simp [homoMultiSourceArrivalMap, hk],
      sum_otherArrival, sum_delivery_pos _ _ _ (by omega), ← homoMultiVExt_coe v k, hk]
    simp only [Ico_self, sum_empty, zero_add, Nat.add_sub_cancel, Nat.cast_one]
    have hs : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    constructor <;> intro h <;> [linear_combination h + (lamBar * homoMultiVExt v 1) * hs;
      linear_combination h - (lamBar * homoMultiVExt v 1) * hs]
  refine ⟨fun h ↦ ⟨h0_iff.mp (h 0), (h1_iff ⟨1, by omega⟩ rfl).mp (h _), fun i hi2 hin ↦ ?_⟩,
    fun ⟨h0, h1, h2⟩ k ↦ ?_⟩
  · exact homoMultiVExt_of_le v hin ▸
      (shsRow_ge_two_iff n lam₁ lamBar μ v ⟨i, Nat.lt_succ_of_le hin⟩ hi2).mp (h _)
  · rcases eq_or_ne (k : ℕ) 0 with h | hk0; · obtain rfl : k = 0 := Fin.ext h; exact h0_iff.mpr h0
    rcases eq_or_ne (k : ℕ) 1 with hk1 | hk1; · exact (h1_iff k hk1).mpr h1
    exact (shsRow_ge_two_iff n lam₁ lamBar μ v k (by omega)).mpr
      (by simpa [homoMultiVExt_coe] using h2 (k : ℕ) (by omega) (Nat.le_of_lt_succ k.2))
private theorem Icc_insert_right {a b : ℕ} (h : a ≤ b + 1) :
    Icc a (b + 1) = insert (b + 1) (Icc a b) := by ext x; simp only [mem_Icc, mem_insert]; omega
private theorem sum_Icc_split (f : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    (∑ l ∈ Icc a c, f l) = (∑ l ∈ Icc a b, f l) + ∑ l ∈ Icc (b + 1) c, f l := by
  rw [← sum_union (disjoint_iff_ne.mpr fun x hx y hy ↦ by
    have := (mem_Icc.mp hx).2; have := (mem_Icc.mp hy).1; omega)]
  exact congrArg (∑ l ∈ ·, f l) (by ext x; simp only [mem_Icc, mem_union]; omega)
private theorem sum_Icc_two_split (u : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (∑ l ∈ Icc 2 k, ((l - 1 : ℕ) : ℝ) * u l) = u 2 + ∑ l ∈ Icc 3 k, ((l - 1 : ℕ) : ℝ) * u l := by
  rw [sum_Icc_split _ (by decide : 2 ≤ 2 + 1) hk, show Icc 2 2 = {2} from rfl, sum_singleton]; ring
private theorem sum_homoMultiW_Icc {n : ℕ} (v : Fin (n + 1) → ℝ) {k i : ℕ} (hki : k ≤ i) :
    (∑ j ∈ Icc (k + 1) i, homoMultiW v j) = homoMultiVExt v i - homoMultiVExt v k := by
  induction i with | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hki; simp | succ i ih =>
    rcases Nat.of_le_succ hki with hlt | rfl <;>
      [rw [Icc_insert_right (by omega), sum_insert (by simp), ih hlt, homoMultiW]; skip] <;> simp
private theorem double_sum_Ico_Icc_eq_weighted_sum (f : ℕ → ℝ) (i : ℕ) :
    (∑ k ∈ Ico 1 i, ∑ j ∈ Icc (k + 1) i, f j) = ∑ j ∈ Icc 2 i, ((j - 1 : ℕ) : ℝ) * f j := by
  induction i with | zero => simp | succ i ih =>
    rcases eq_or_ne i 0 with rfl | hi0; · simp
    have hi1 : 1 ≤ i := by omega
    rw [sum_Ico_succ_top hi1, sum_congr rfl fun k hk ↦ by rw [Icc_insert_right
      (by have := (mem_Ico.mp hk).2; omega), sum_insert (by simp)], sum_add_distrib, ih,
      show (∑ j ∈ Icc (i + 1) (i + 1), f j) = f (i + 1) by simp,
      show (∑ _k ∈ Ico 1 i, f (i + 1)) = ((i - 1 : ℕ) : ℝ) * f (i + 1) by simp [Nat.card_Ico],
      Icc_insert_right (by omega), sum_insert (by simp), Nat.add_sub_cancel,
      show (i : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel hi1).symm]; ring
private theorem sum_weighted_homoMultiW_Icc {n : ℕ} (v : Fin (n + 1) → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (∑ l ∈ Icc 2 j, ((l - 1 : ℕ) : ℝ) * homoMultiW v l) =
      ((j - 1 : ℕ) : ℝ) * homoMultiVExt v j - ∑ r ∈ Ico 1 j, homoMultiVExt v r := by
  induction j with | zero => omega | succ j ih =>
    rcases eq_or_ne j 0 with rfl | hj0; · simp
    have hj1 : 1 ≤ j := by omega
    rw [Icc_insert_right (by omega), sum_insert (by simp), ih hj1, sum_Ico_succ_top hj1, homoMultiW,
      Nat.add_sub_cancel, show (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 by
        exact_mod_cast (Nat.sub_add_cancel hj1).symm]; ring
/-- First-order difference form of the `i`-th component equation (`2 \le i \le n`). -/
theorem homoMulti_diff_first_order {n : ℕ} {lam₁ lamBar μ : ℝ} {v : Fin (n + 1) → ℝ}
    (hv : IsHomoMultiSHSSolution n lam₁ lamBar μ v) {i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n) :
    1 + (i : ℝ) * lamBar * homoMultiW v (i + 1) = ((n + 1 - i : ℕ) : ℝ) * lam₁ * homoMultiW v i +
      μ * ∑ k ∈ Ico 1 i, ∑ j ∈ Icc (k + 1) i, homoMultiW v j := by
  have hred := ((isHomoMultiSHSSolution_iff_reduced (by omega) lam₁ lamBar μ v).mp hv).2.2 i hi2 hin
  rw [← sum_congr rfl fun _ hk ↦ (sum_homoMultiW_Icc v (Nat.le_of_lt (mem_Ico.mp hk).2)).symm,
    sum_sub_distrib]; simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, homoMultiW,
    Nat.add_sub_cancel]; linarith
/-- Second-order difference recurrence for `w_k = v_k - v_{k-1}` (`2 \le i \le n - 1`). -/
theorem homoMulti_diff_second_order {n : ℕ} {lam₁ lamBar μ : ℝ} {v : Fin (n + 1) → ℝ}
    (hv : IsHomoMultiSHSSolution n lam₁ lamBar μ v) {i : ℕ} (hi2 : 2 ≤ i) (hin : i + 1 ≤ n) :
    (((n - i : ℕ) : ℝ) * lam₁ + (i : ℝ) * lamBar + (i : ℝ) * μ) * homoMultiW v (i + 1) =
      ((n + 1 - i : ℕ) : ℝ) * lam₁ * homoMultiW v i +
        ((i + 1 : ℕ) : ℝ) * lamBar * homoMultiW v (i + 2) := by
  have eq1 := homoMulti_diff_first_order hv hi2 (by omega)
  have eq2 := homoMulti_diff_first_order hv (by omega : 2 ≤ i + 1) hin
  rw [double_sum_Ico_Icc_eq_weighted_sum] at eq1 eq2; rw [Icc_insert_right (by omega), sum_insert
    (by simp), Nat.add_sub_cancel, Nat.succ_sub_succ n i, Nat.cast_add, Nat.cast_one] at eq2
  rw [Nat.cast_add, Nat.cast_one]; linarith
private theorem pos_of_step {u : ℕ → ℝ} {j b : ℕ} (hu0 : 0 < u j)
    (hstep : ∀ k : ℕ, j ≤ k → k < b → (∀ l : ℕ, j ≤ l → l ≤ k → 0 < u l) → 0 < u (k + 1))
    {i : ℕ} (hji : j ≤ i) (hib : i ≤ b) : 0 < u i := by
  induction i using Nat.strong_induction_on with | ind i ih =>
  rcases eq_or_lt_of_le hji with rfl | _; · exact hu0
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact hstep k (by omega) (by omega) fun l hjl hlk ↦ ih l (by omega) hjl (by omega)
private theorem pos_of_rec_eq {n : ℕ} {a b μ s : ℝ} (c0 : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hμ : 0 < μ) (hs : 0 ≤ s) (hc0 : 0 ≤ c0) {u : ℕ → ℝ} {j : ℕ} (hj2 : 2 ≤ j) (hu0 : 0 < u j)
    (hrec : ∀ k : ℕ, j ≤ k → (k : ℝ) * b * u (k + 1) = s + ((n + 1 - k : ℕ) : ℝ) * a * u k +
      μ * (c0 + ∑ l ∈ Icc (j + 1) k, ((l - 1 : ℕ) : ℝ) * u l))
    {i : ℕ} (hji : j ≤ i) (hin : i ≤ n + 1) : 0 < u i :=
  pos_of_step hu0 (fun k hjk _ ih ↦ by
    have hk : 0 < k ∧ 0 < n + 1 - k ∧ 0 < u k := ⟨by omega, by omega, ih k hjk le_rfl⟩
    have := hk.1; have := hk.2.1; have := hk.2.2
    have hsum : 0 ≤ μ * (c0 + ∑ l ∈ Icc (j + 1) k, ((l - 1 : ℕ) : ℝ) * u l) :=
      mul_nonneg hμ.le (add_nonneg hc0 (sum_nonneg fun l hl ↦ by
        have := ih l (by have := (mem_Icc.mp hl).1; omega) (mem_Icc.mp hl).2; positivity))
    exact pos_of_mul_pos_right (by linarith [hrec k hjk,
      show 0 < ((n + 1 - k : ℕ) : ℝ) * a * u k by positivity] : 0 < (k : ℝ) * b * _)
      (by positivity)) hji hin
private noncomputable def homoMultiCDStep (n : ℕ) (a b μ : ℝ) (m : ℕ) (u3 u2 : ℝ) : ℝ :=
  ((((n - (m + 2) : ℕ) : ℝ) * a + ((m + 2 : ℕ) : ℝ) * b + ((m + 2 : ℕ) : ℝ) * μ) /
    (((m + 3 : ℕ) : ℝ) * b)) * u3 - (a * ((n - (m + 1) : ℕ) : ℝ) / (((m + 3 : ℕ) : ℝ) * b)) * u2
private noncomputable def cdRec (n : ℕ) (a b μ u2 u3 : ℝ) : ℕ → ℝ
  | 0 | 1 => 0 | 2 => u2 | 3 => u3
  | m + 4 => homoMultiCDStep n a b μ m (cdRec n a b μ u2 u3 (m + 3)) (cdRec n a b μ u2 u3 (m + 2))
/-- Recursive slope coefficients `c_j` expressing `w_j = c_j v_1 + d_j` in terms of `v_1`. -/
noncomputable def homoMultiC (n : ℕ) (lam₁ lamBar μ : ℝ) : ℕ → ℝ :=
  cdRec n lam₁ lamBar μ ((n : ℝ) * lam₁ / lamBar)
    ((n : ℝ) * lam₁ * (((n - 1 : ℕ) : ℝ) * lam₁ + μ) / (2 * lamBar ^ 2))
@[simp] theorem homoMultiC_two (n : ℕ) (lam₁ lamBar μ : ℝ) :
    homoMultiC n lam₁ lamBar μ 2 = (n : ℝ) * lam₁ / lamBar := by unfold homoMultiC cdRec; rfl
@[simp] theorem homoMultiC_three (n : ℕ) (lam₁ lamBar μ : ℝ) : homoMultiC n lam₁ lamBar μ 3 =
    (n : ℝ) * lam₁ * (((n - 1 : ℕ) : ℝ) * lam₁ + μ) / (2 * lamBar ^ 2) := by
  unfold homoMultiC cdRec; rfl
/-- Recursive intercept coefficients `d_j` expressing `w_j = c_j v_1 + d_j` in terms of `v_1`. -/
noncomputable def homoMultiD (n : ℕ) (lam₁ lamBar μ : ℝ) : ℕ → ℝ :=
  cdRec n lam₁ lamBar μ (-1 / lamBar)
    (-1 / (2 * lamBar) - (((n - 1 : ℕ) : ℝ) * lam₁ + μ) / (2 * lamBar ^ 2))
@[simp] theorem homoMultiD_two (n : ℕ) (lam₁ lamBar μ : ℝ) :
    homoMultiD n lam₁ lamBar μ 2 = -1 / lamBar := by unfold homoMultiD cdRec; rfl
@[simp] theorem homoMultiD_three (n : ℕ) (lam₁ lamBar μ : ℝ) : homoMultiD n lam₁ lamBar μ 3 =
    -1 / (2 * lamBar) - (((n - 1 : ℕ) : ℝ) * lam₁ + μ) / (2 * lamBar ^ 2) := by
  unfold homoMultiD cdRec; rfl
private theorem cd_first_order (n : ℕ) (a b μ s u2 u3 : ℝ) (hb : b ≠ 0)
    (hbase : s + 2 * b * u3 = ((n - 1 : ℕ) : ℝ) * a * u2 + μ * u2) {i : ℕ} (hi2 : 2 ≤ i) :
    s + (i : ℝ) * b * cdRec n a b μ u2 u3 (i + 1) = ((n + 1 - i : ℕ) : ℝ) * a *
      cdRec n a b μ u2 u3 i + μ * ∑ j ∈ Icc 2 i, ((j - 1 : ℕ) : ℝ) * cdRec n a b μ u2 u3 j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi2; clear hi2; induction m with
  | zero => rw [show Icc 2 2 = {2} from rfl, sum_singleton, show n + 1 - 2 = n - 1 by omega]
            dsimp [cdRec]; push_cast; linarith
  | succ m ih =>
    rw [show m + 1 + 2 = m + 3 from rfl, show m + 3 + 1 = m + 4 from rfl, Icc_insert_right
      (by omega), sum_insert (by simp), show n + 1 - (m + 3) = n - (m + 2) by omega,
      show m + 3 - 1 = m + 2 by omega]; rw [show m + 2 + 1 = m + 3 from rfl,
      show n + 1 - (m + 2) = n - (m + 1) by omega] at ih
    have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    change s + ((m + 3 : ℕ) : ℝ) * b * homoMultiCDStep n a b μ m _ _ = _
    unfold homoMultiCDStep; field_simp; linear_combination ih
/-- First-order cumulative recurrence satisfied by `c_i` for all `2 \le i`. -/
theorem homoMultiC_first_order (n : ℕ) (lam₁ lamBar μ : ℝ) (hBar : lamBar ≠ 0) {i : ℕ}
    (hi2 : 2 ≤ i) : (i : ℝ) * lamBar * homoMultiC n lam₁ lamBar μ (i + 1) =
      ((n + 1 - i : ℕ) : ℝ) * lam₁ * homoMultiC n lam₁ lamBar μ i +
        μ * ∑ k ∈ Ico 1 i, ∑ j ∈ Icc (k + 1) i, homoMultiC n lam₁ lamBar μ j := by
  rw [double_sum_Ico_Icc_eq_weighted_sum, ← zero_add (_ * _ * _)]; unfold homoMultiC
  exact cd_first_order n lam₁ lamBar μ 0 _ _ hBar (by field_simp; ring) hi2
/-- First-order cumulative recurrence satisfied by `d_i` for all `2 \le i`. -/
theorem homoMultiD_first_order (n : ℕ) (lam₁ lamBar μ : ℝ) (hBar : lamBar ≠ 0) {i : ℕ}
    (hi2 : 2 ≤ i) : 1 + (i : ℝ) * lamBar * homoMultiD n lam₁ lamBar μ (i + 1) =
      ((n + 1 - i : ℕ) : ℝ) * lam₁ * homoMultiD n lam₁ lamBar μ i +
        μ * ∑ k ∈ Ico 1 i, ∑ j ∈ Icc (k + 1) i, homoMultiD n lam₁ lamBar μ j := by
  rw [double_sum_Ico_Icc_eq_weighted_sum]; unfold homoMultiD
  exact cd_first_order n lam₁ lamBar μ 1 _ _ hBar (by field_simp; ring) hi2
/-- Strict positivity `c_i > 0` for all `2 \le i \le n + 1` under positive rates. -/
theorem homoMultiC_pos {n : ℕ} {lam₁ lamBar μ : ℝ} (hlam₁ : 0 < lam₁) (hBar : 0 < lamBar)
    (hμ : 0 < μ) {i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n + 1) : 0 < homoMultiC n lam₁ lamBar μ i := by
  have : 1 ≤ n := by omega
  have hc2 : 0 < homoMultiC n lam₁ lamBar μ 2 := by rw [homoMultiC_two]; positivity
  refine pos_of_rec_eq _ hlam₁ hBar hμ le_rfl hc2.le le_rfl hc2 (fun m hm2 ↦ ?_) hi2 hin
  have h := homoMultiC_first_order n lam₁ lamBar μ hBar.ne' hm2
  rw [double_sum_Ico_Icc_eq_weighted_sum, sum_Icc_two_split _ hm2] at h; linarith
/-- Strict negativity `d_i < 0` for all `2 \le i \le n + 1` under positive rates. -/
theorem homoMultiD_neg {n : ℕ} {lam₁ lamBar μ : ℝ} (hlam₁ : 0 < lam₁) (hBar : 0 < lamBar)
    (hμ : 0 < μ) {i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n + 1) : homoMultiD n lam₁ lamBar μ i < 0 := by
  have hd2 : 0 < -homoMultiD n lam₁ lamBar μ 2 := by simp [homoMultiD_two, neg_div, hBar]
  refine neg_pos.mp (pos_of_rec_eq _ (u := fun k ↦ -homoMultiD n lam₁ lamBar μ k) hlam₁ hBar hμ
    zero_le_one hd2.le le_rfl hd2 (fun m hm2 ↦ ?_) hi2 hin)
  have h := homoMultiD_first_order n lam₁ lamBar μ hBar.ne' hm2
  rw [double_sum_Ico_Icc_eq_weighted_sum, sum_Icc_two_split _ hm2] at h; simp only [mul_neg,
    sum_neg_distrib]; linarith
/-- Initial coordinate value `v_1` obtained from the recursive coefficients `c_j, d_j`. -/
noncomputable def homoMultiV1 (n : ℕ) (lam₁ lamBar μ : ℝ) : ℝ :=
  (1 / ((n : ℝ) * μ) - ∑ j ∈ Icc 2 (n + 1), (((j - 1 : ℕ) : ℝ) / n) * homoMultiD n lam₁ lamBar μ j)
    / ∑ j ∈ Icc 2 (n + 1), (((j - 1 : ℕ) : ℝ) / n) * homoMultiC n lam₁ lamBar μ j
/-- Strict positivity of the denominator `\sum_{j=2}^{n+1} \frac{j-1}{n} c_j` of `v_1`. -/
theorem homoMultiV1_denom_pos {n : ℕ} (hn : 1 ≤ n) {lam₁ lamBar μ : ℝ} (hlam₁ : 0 < lam₁)
    (hBar : 0 < lamBar) (hμ : 0 < μ) :
    0 < ∑ j ∈ Icc 2 (n + 1), (((j - 1 : ℕ) : ℝ) / (n : ℝ)) * homoMultiC n lam₁ lamBar μ j :=
  sum_pos (fun j hj ↦ mul_pos (by have := Nat.sub_pos_of_lt (mem_Icc.mp hj).1; positivity)
    (homoMultiC_pos hlam₁ hBar hμ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2))
    ⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
/-- Strict positivity `v_1 > 0` of the base value `homoMultiV1`. -/
theorem homoMultiV1_pos {n : ℕ} (hn : 1 ≤ n) {lam₁ lamBar μ : ℝ} (hlam₁ : 0 < lam₁)
    (hBar : 0 < lamBar) (hμ : 0 < μ) : 0 < homoMultiV1 n lam₁ lamBar μ :=
  div_pos (sub_pos.mpr (lt_trans (sum_neg (fun j hj ↦ mul_neg_of_pos_of_neg
    (by have := Nat.sub_pos_of_lt (mem_Icc.mp hj).1; positivity)
    (homoMultiD_neg hlam₁ hBar hμ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2))
    ⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩) (by positivity))) (homoMultiV1_denom_pos hn hlam₁ hBar hμ)
private noncomputable def part2Rec (n : ℕ) (a b μ s u0 c0 : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => if j = 0 then u0 else 0
  | k + 1 => if k + 1 < j then 0 else if k + 1 = j then u0 else
      (s + ((n + 1 - k : ℕ) : ℝ) * a * part2Rec n a b μ s u0 c0 j k + μ * (c0 + ∑ l : Fin (k + 1),
        if j + 1 ≤ (l : ℕ) then (((l : ℕ) - 1 : ℕ) : ℝ) * part2Rec n a b μ s u0 c0 j l else 0)) /
        (k * b)
private theorem part2Rec_succ {n : ℕ} {a b μ s u0 c0 : ℝ} {j k : ℕ} (hjk : j ≤ k) :
    part2Rec n a b μ s u0 c0 j (k + 1) = (s + ((n + 1 - k : ℕ) : ℝ) * a *
      part2Rec n a b μ s u0 c0 j k + μ * (c0 + ∑ l ∈ Icc (j + 1) k, ((l - 1 : ℕ) : ℝ) *
      part2Rec n a b μ s u0 c0 j l)) / ((k : ℝ) * b) := by
  (conv_lhs => unfold part2Rec); simp only [show ¬ k + 1 < j by omega, show k + 1 ≠ j by omega,
    ↓reduceIte]; rw [Fin.sum_univ_eq_sum_range (fun l ↦ if j + 1 ≤ l then ((l : ℕ) - 1 : ℕ) *
    part2Rec n a b μ s u0 c0 j l else 0), ← sum_filter, show filter (j + 1 ≤ ·) (range (k + 1)) =
    Icc (j + 1) k by ext l; simp only [mem_filter, mem_range, mem_Icc]; omega]
/-- Inductive slope coefficients `a_k` (`j \le k \le n + 1`) for `w_k = a_k v_j + b_k`. -/
noncomputable def homoMultiA (n : ℕ) (lam₁ lamBar μ : ℝ) (j : ℕ) : ℕ → ℝ :=
  part2Rec n lam₁ lamBar μ 0 1 ((j - 1 : ℕ) : ℝ) j
@[simp] theorem homoMultiA_self (n : ℕ) (lam₁ lamBar μ : ℝ) (j : ℕ) :
    homoMultiA n lam₁ lamBar μ j j = 1 := by cases j <;> simp [homoMultiA, part2Rec]
/-- Step recurrence for `homoMultiA` when `j \le k`. -/
theorem homoMultiA_succ (n : ℕ) (lam₁ lamBar μ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    homoMultiA n lam₁ lamBar μ j (k + 1) = (((n + 1 - k : ℕ) : ℝ) * lam₁ / ((k : ℝ) * lamBar)) *
      homoMultiA n lam₁ lamBar μ j k + (μ / ((k : ℝ) * lamBar)) *
      ∑ l ∈ Icc j k, ((l - 1 : ℕ) : ℝ) * homoMultiA n lam₁ lamBar μ j l := by
  rw [show Icc j k = insert j (Icc (j + 1) k) by ext x; simp only [mem_Icc, mem_insert]; omega,
    sum_insert (by simp), homoMultiA_self]; unfold homoMultiA; rw [part2Rec_succ hjk]; ring
/-- Inductive intercept coefficients `b_k` (`j \le k \le n + 1`) for `w_k = a_k v_j + b_k`. -/
noncomputable def homoMultiB (n : ℕ) (lam₁ lamBar μ : ℝ) (v : ℕ → ℝ) (j : ℕ) : ℕ → ℝ :=
  part2Rec n lam₁ lamBar μ (-1) (-v (j - 1)) (-∑ r ∈ Ico 1 j, v r) j
@[simp] theorem homoMultiB_self (n : ℕ) (lam₁ lamBar μ : ℝ) (v : ℕ → ℝ) {j : ℕ} (_hj : 1 ≤ j) :
    homoMultiB n lam₁ lamBar μ v j j = -v (j - 1) := by cases j <;> simp [homoMultiB, part2Rec]
/-- Step recurrence for `homoMultiB` when `j \le k`. -/
theorem homoMultiB_succ (n : ℕ) (lam₁ lamBar μ : ℝ) (v : ℕ → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    homoMultiB n lam₁ lamBar μ v j (k + 1) = -1 / ((k : ℝ) * lamBar) +
      (((n + 1 - k : ℕ) : ℝ) * lam₁ / ((k : ℝ) * lamBar)) * homoMultiB n lam₁ lamBar μ v j k +
      (μ / ((k : ℝ) * lamBar)) * ((∑ l ∈ Icc (j + 1) k, ((l - 1 : ℕ) : ℝ) *
        homoMultiB n lam₁ lamBar μ v j l) - ∑ r ∈ Ico 1 j, v r) := by
  unfold homoMultiB; rw [part2Rec_succ hjk]; ring
/-- Strict positivity `a_i > 0` for all `j \le i \le n + 1` when `2 \le j \le n`. -/
theorem homoMultiA_pos {n : ℕ} {lam₁ lamBar μ : ℝ} (hlam₁ : 0 < lam₁) (hBar : 0 < lamBar)
    (hμ : 0 < μ) {j i : ℕ} (hj2 : 2 ≤ j) (hji : j ≤ i) (hin : i ≤ n + 1) :
    0 < homoMultiA n lam₁ lamBar μ j i :=
  pos_of_rec_eq ((j - 1 : ℕ) : ℝ) hlam₁ hBar hμ le_rfl (by positivity) hj2 (by simp)
    (fun k hjk ↦ by have : 0 < k := by omega
                    unfold homoMultiA; rw [part2Rec_succ hjk]; field_simp) hji hin
/-- Strict negativity `b_i < 0` for all `j \le i \le n + 1` when `v_1, \dots, v_{j-1} > 0`. -/
theorem homoMultiB_neg {n : ℕ} {lam₁ lamBar μ : ℝ} (hlam₁ : 0 < lam₁) (hBar : 0 < lamBar)
    (hμ : 0 < μ) {v : ℕ → ℝ} {j : ℕ} (hj2 : 2 ≤ j) (hvpos : ∀ r ∈ Ico 1 j, 0 < v r)
    {i : ℕ} (hji : j ≤ i) (hin : i ≤ n + 1) : homoMultiB n lam₁ lamBar μ v j i < 0 :=
  neg_pos.mp (pos_of_rec_eq (∑ r ∈ Ico 1 j, v r) (u := fun k ↦ -homoMultiB n lam₁ lamBar μ v j k)
    hlam₁ hBar hμ zero_le_one (sum_nonneg fun r hr ↦ (hvpos r hr).le) hj2
    (by rw [homoMultiB_self _ _ _ _ _ (by omega), neg_neg]; exact hvpos _ (mem_Ico.mpr ⟨by omega,
      by omega⟩)) (fun k hjk ↦ by have : 0 < k := (by omega); rw [homoMultiB_succ _ _ _ _ _ hjk]
                                  simp only [mul_neg, sum_neg_distrib]; field_simp; ring) hji hin)
/-- Inductive step formula computing `v_j` (`2 \le j \le n`) from `v_1, \dots, v_{j-1}`. -/
noncomputable def homoMultiNextV (n : ℕ) (lam₁ lamBar μ : ℝ) (v : ℕ → ℝ) (j : ℕ) : ℝ :=
  (1 / (n * μ) + (∑ i ∈ Ico 1 j, v i) / n - ∑ i ∈ Icc (j + 1) (n + 1), (((i - 1 : ℕ) : ℝ) / n) *
    homoMultiB n lam₁ lamBar μ v j i) / (((j - 1 : ℕ) : ℝ) / n +
    ∑ i ∈ Icc (j + 1) (n + 1), (((i - 1 : ℕ) : ℝ) / n) * homoMultiA n lam₁ lamBar μ j i)
/-- Strict positivity of the denominator of `homoMultiNextV` for `2 \le j \le n`. -/
theorem homoMultiNextV_denom_pos {n : ℕ} {lam₁ lamBar μ : ℝ} (hlam₁ : 0 < lam₁) (hBar : 0 < lamBar)
    (hμ : 0 < μ) {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n) : 0 < ((j - 1 : ℕ) : ℝ) / n +
      ∑ i ∈ Icc (j + 1) (n + 1), (((i - 1 : ℕ) : ℝ) / n) * homoMultiA n lam₁ lamBar μ j i := by
  have hj0 : 0 < j - 1 ∧ 0 < n := ⟨by omega, by omega⟩; have := hj0.1; have := hj0.2
  exact add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg fun i hi ↦ mul_nonneg (by positivity)
    (homoMultiA_pos hlam₁ hBar hμ hj2 (by have := (mem_Icc.mp hi).1; omega) (mem_Icc.mp hi).2).le)
/-- If `v_1, \dots, v_{j-1} > 0`, then `homoMultiNextV` is strictly positive. -/
theorem homoMultiNextV_pos {n : ℕ} {lam₁ lamBar μ : ℝ} (hlam₁ : 0 < lam₁) (hBar : 0 < lamBar)
    (hμ : 0 < μ) {v : ℕ → ℝ} {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n)
    (hvpos : ∀ r ∈ Ico 1 j, 0 < v r) : 0 < homoMultiNextV n lam₁ lamBar μ v j := by
  unfold homoMultiNextV; have : 0 < n := by omega
  refine div_pos (sub_pos.mpr (lt_of_le_of_lt (sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (homoMultiB_neg hlam₁ hBar hμ hj2 hvpos (by have := (mem_Icc.mp hi).1; omega)
      (mem_Icc.mp hi).2).le) (add_pos_of_pos_of_nonneg (by positivity)
        (div_nonneg (sum_nonneg fun i hi ↦ (hvpos i hi).le) (by positivity)))))
    (homoMultiNextV_denom_pos hlam₁ hBar hμ hj2 hjn)
/-- Exact steady-state solution vector `\mathbf{v} = (v_0, v_1, \dots, v_n)`. -/
noncomputable def homoMultiV (n : ℕ) (lam₁ lamBar μ : ℝ) (k : Fin (n + 1)) : ℝ :=
  homoMultiV1 n lam₁ lamBar μ + ∑ j ∈ Icc 2 (if (k : ℕ) = 0 then n + 1 else (k : ℕ)),
    (homoMultiC n lam₁ lamBar μ j * homoMultiV1 n lam₁ lamBar μ + homoMultiD n lam₁ lamBar μ j)
/-- Average Age of Information `\Delta_1 = v_0` of the tracked source. -/
noncomputable def homoMultiAoI (n : ℕ) (lam₁ lamBar μ : ℝ) : ℝ := homoMultiV n lam₁ lamBar μ 0
@[simp] theorem homoMultiAoI_def (n : ℕ) (lam₁ lamBar μ : ℝ) :
    homoMultiAoI n lam₁ lamBar μ = homoMultiV n lam₁ lamBar μ 0 := by unfold homoMultiAoI; rfl
private theorem homoMultiVExt_homoMultiV (n : ℕ) (a b μ : ℝ) {i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) : homoMultiVExt (homoMultiV n a b μ) i = homoMultiV1 n a b μ +
      ∑ j ∈ Icc 2 i, (homoMultiC n a b μ j * homoMultiV1 n a b μ + homoMultiD n a b μ j) := by
  rcases Nat.of_le_succ hin with hle | rfl
  · rw [homoMultiVExt_of_le _ hle]; unfold homoMultiV; simp [show ¬ i = 0 by omega]
  · rw [homoMultiVExt_succ_self]; unfold homoMultiV; simp
@[simp] private theorem homoMultiVExt_homoMultiV_one (n : ℕ) (a b μ : ℝ) :
    homoMultiVExt (homoMultiV n a b μ) 1 = homoMultiV1 n a b μ := by
  rw [homoMultiVExt_homoMultiV n a b μ le_rfl (by omega)]; simp
private theorem homoMultiW_homoMultiV (n : ℕ) (a b μ : ℝ) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n + 1) :
    homoMultiW (homoMultiV n a b μ) k =
      homoMultiC n a b μ k * homoMultiV1 n a b μ + homoMultiD n a b μ k := by
  unfold homoMultiW; rw [homoMultiVExt_homoMultiV n a b μ (by omega) hkn,
    homoMultiVExt_homoMultiV n a b μ (by omega) (by omega),
    show Icc 2 k = insert k (Icc 2 (k - 1)) by ext x; simp only [mem_Icc, mem_insert]; omega,
    sum_insert (by simp; omega)]; ring
private theorem sum_fin_succ_eq_sum_Ico {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (∑ l : Fin n, v l.succ) = ∑ r ∈ Ico 1 (n + 1), homoMultiVExt v r := by
  simp_rw [show ∀ l : Fin n, v l.succ = homoMultiVExt v ((l : ℕ) + 1) from fun l ↦
    (homoMultiVExt_of_le v l.2).symm]; rw [Fin.sum_univ_eq_sum_range (fun m ↦
    homoMultiVExt v (m + 1)), sum_range_succ_eq_sum_Ico]
private theorem sum_weighted_affine (a b : ℕ) (f w c d : ℕ → ℝ) (x : ℝ)
    (h : ∀ l ∈ Icc a b, w l = c l * x + d l) : (∑ l ∈ Icc a b, f l * w l) =
      (∑ l ∈ Icc a b, f l * c l) * x + ∑ l ∈ Icc a b, f l * d l := by
  rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun l hl ↦ by rw [h l hl]; ring
private theorem sum_div_n_weighted (n a b : ℕ) (w : ℕ → ℝ) :
    (∑ l ∈ Icc a b, (((l - 1 : ℕ) : ℝ) / (n : ℝ)) * w l) =
      (∑ l ∈ Icc a b, ((l - 1 : ℕ) : ℝ) * w l) / (n : ℝ) := by
  rw [sum_div]; exact sum_congr rfl fun l _ ↦ by ring
private theorem coord_zero_iff_sum_div_n_w {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    (v : Fin (n + 1) → ℝ) : ((n : ℝ) * μ * v 0 = 1 + μ * ∑ l : Fin n, v l.succ) ↔
      (∑ l ∈ Icc 2 (n + 1), (((l - 1 : ℕ) : ℝ) / (n : ℝ)) * homoMultiW v l) = 1 / (n * μ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw := sum_weighted_homoMultiW_Icc v (by omega : 1 ≤ n + 1)
  rw [Nat.add_sub_cancel, homoMultiVExt_succ_self, ← sum_fin_succ_eq_sum_Ico] at hw
  rw [sum_div_n_weighted, div_eq_iff hn0, hw, (by field_simp : 1 / ((n : ℝ) * μ) * n = 1 / μ),
    eq_div_iff hμ]; constructor <;> intro h <;> linarith
private theorem sum_div_n_cd_eq_iff {n : ℕ} (hn : 1 ≤ n) {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : 0 < μ) (x : ℝ) : (∑ l ∈ Icc 2 (n + 1), (((l - 1 : ℕ) : ℝ) / (n : ℝ)) *
      homoMultiC n a b μ l) * x + ∑ l ∈ Icc 2 (n + 1), (((l - 1 : ℕ) : ℝ) / (n : ℝ)) *
      homoMultiD n a b μ l = 1 / ((n : ℝ) * μ) ↔ x = homoMultiV1 n a b μ := by
  unfold homoMultiV1; rw [eq_div_iff (homoMultiV1_denom_pos hn ha hb hμ).ne']
  constructor <;> intro h <;> linear_combination h
private theorem affine_cd_first_order {n i : ℕ} {lam₁ lamBar μ : ℝ} (hBar : lamBar ≠ 0)
    (hi2 : 2 ≤ i) (x : ℝ) : 1 + (i : ℝ) * lamBar *
      (homoMultiC n lam₁ lamBar μ (i + 1) * x + homoMultiD n lam₁ lamBar μ (i + 1)) =
    ((n + 1 - i : ℕ) : ℝ) * lam₁ * (homoMultiC n lam₁ lamBar μ i * x +
      homoMultiD n lam₁ lamBar μ i) + μ * ∑ j ∈ Icc 2 i, ((j - 1 : ℕ) : ℝ) *
      (homoMultiC n lam₁ lamBar μ j * x + homoMultiD n lam₁ lamBar μ j) := by
  have hc := homoMultiC_first_order n lam₁ lamBar μ hBar hi2
  have hd := homoMultiD_first_order n lam₁ lamBar μ hBar hi2
  rw [double_sum_Ico_Icc_eq_weighted_sum] at hc hd; linear_combination hc * x + hd -
    μ * sum_weighted_affine 2 i (fun j ↦ ((j - 1 : ℕ) : ℝ)) _ (homoMultiC n lam₁ lamBar μ)
      (homoMultiD n lam₁ lamBar μ) x fun _ _ ↦ rfl
private theorem homoMultiW_eq_affine {n : ℕ} {a b μ : ℝ} (hb : b ≠ 0) {v : Fin (n + 1) → ℝ}
    (hv : IsHomoMultiSHSSolution n a b μ v) {j : ℕ} (hj2 : 2 ≤ j) (p q : ℕ → ℝ) (x : ℝ)
    (h0 : homoMultiW v j = p j * x + q j) (hs : ∀ i : ℕ, j ≤ i → i ≤ n → 1 + (i : ℝ) * b *
      (p (i + 1) * x + q (i + 1)) = ((n + 1 - i : ℕ) : ℝ) * a * (p i * x + q i) + μ *
      ((∑ l ∈ Icc 2 j, ((l - 1 : ℕ) : ℝ) * homoMultiW v l) + ∑ l ∈ Icc (j + 1) i,
        ((l - 1 : ℕ) : ℝ) * (p l * x + q l))) {k : ℕ} (hjk : j ≤ k) (hkn : k ≤ n + 1) :
    homoMultiW v k = p k * x + q k := by
  induction k using Nat.strong_induction_on with | ind k ih =>
  rcases eq_or_lt_of_le hjk with rfl | _; · exact h0
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hd := homoMulti_diff_first_order hv (by omega : 2 ≤ i) (by omega)
  rw [double_sum_Ico_Icc_eq_weighted_sum, sum_Icc_split _ (by omega : 2 ≤ j + 1) (by omega),
    sum_congr (s₁ := Icc (j + 1) i) rfl fun l hl ↦ by
      rw [ih l (by have := (mem_Icc.mp hl).2; omega) (by have := (mem_Icc.mp hl).1; omega)
        (by have := (mem_Icc.mp hl).2; omega)], ih i (by omega) (by omega) (by omega)] at hd
  apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega) : (i : ℝ) ≠ 0) hb)
  linear_combination hd - hs i (by omega) (by omega)
/-- Any solution `\mathbf{v}` satisfies `w_k = c_k v_1 + d_k` for `2 \le k \le n + 1`. -/
theorem homoMultiW_eq_part1_of_solution {n : ℕ} {lam₁ lamBar μ : ℝ} (hBar : lamBar ≠ 0)
    {v : Fin (n + 1) → ℝ} (hv : IsHomoMultiSHSSolution n lam₁ lamBar μ v) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ n + 1) : homoMultiW v k =
      homoMultiC n lam₁ lamBar μ k * homoMultiVExt v 1 + homoMultiD n lam₁ lamBar μ k := by
  have hb : homoMultiW v 2 = homoMultiC n lam₁ lamBar μ 2 * homoMultiVExt v 1 +
      homoMultiD n lam₁ lamBar μ 2 := by
    have hred := ((isHomoMultiSHSSolution_iff_reduced (by omega) lam₁ lamBar μ v).mp hv).2.1
    simp only [homoMultiW, Nat.reduceSub, homoMultiC_two, homoMultiD_two]
    rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hBar]; linarith
  refine homoMultiW_eq_affine hBar hv le_rfl _ _ _ hb (fun i hi2 _ ↦ ?_) hk2 hkn
  rw [sum_Icc_two_split (homoMultiW v) le_rfl, show Icc 3 2 = ∅ by decide, sum_empty, add_zero, hb,
    ← sum_Icc_two_split (fun l ↦ homoMultiC n lam₁ lamBar μ l * _ + homoMultiD n lam₁ lamBar μ l)
      hi2]; exact affine_cd_first_order hBar hi2 _
/-- Any solution `\mathbf{v}` satisfies `w_k = a_k v_j + b_k` for `2 \le j \le k \le n + 1`. -/
theorem homoMultiW_eq_part2_of_solution {n : ℕ} {lam₁ lamBar μ : ℝ} (hBar : lamBar ≠ 0)
    {v : Fin (n + 1) → ℝ} (hv : IsHomoMultiSHSSolution n lam₁ lamBar μ v) {j k : ℕ} (hj2 : 2 ≤ j)
    (hjk : j ≤ k) (hkn : k ≤ n + 1) : homoMultiW v k = homoMultiA n lam₁ lamBar μ j k *
      homoMultiVExt v j + homoMultiB n lam₁ lamBar μ (homoMultiVExt v) j k := by
  refine homoMultiW_eq_affine hBar hv hj2 (homoMultiA n lam₁ lamBar μ j)
    (homoMultiB n lam₁ lamBar μ (homoMultiVExt v) j) (homoMultiVExt v j)
    (by rw [homoMultiA_self, homoMultiB_self _ _ _ _ _ (by omega)]; unfold homoMultiW; ring)
    (fun i hji _ ↦ ?_) hjk hkn
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_weighted_homoMultiW_Icc v (by omega : 1 ≤ j), sum_weighted_affine (j + 1) i
    (fun l ↦ ((l - 1 : ℕ) : ℝ)) _ (homoMultiA n lam₁ lamBar μ j)
    (homoMultiB n lam₁ lamBar μ (homoMultiVExt v) j) (homoMultiVExt v j) fun _ _ ↦ rfl]
  unfold homoMultiA homoMultiB; rw [part2Rec_succ hji, part2Rec_succ hji]; field_simp; ring
/-- `homoMultiV n lam₁ lamBar μ` solves the steady-state multi-source SHS linear system. -/
theorem isHomoMultiSHSSolution_homoMultiV {n : ℕ} (hn : 1 ≤ n) {lam₁ lamBar μ : ℝ}
    (hlam₁ : 0 < lam₁) (hBar : 0 < lamBar) (hμ : 0 < μ) :
    IsHomoMultiSHSSolution n lam₁ lamBar μ (homoMultiV n lam₁ lamBar μ) := by
  rw [isHomoMultiSHSSolution_iff_reduced hn lam₁ lamBar μ _]; refine ⟨?_, ?_, fun i hi2 hin ↦ ?_⟩
  · rw [coord_zero_iff_sum_div_n_w hn hμ.ne', sum_weighted_affine 2 (n + 1)
      (fun l ↦ ((l - 1 : ℕ) : ℝ) / (n : ℝ)) _ (homoMultiC n lam₁ lamBar μ)
      (homoMultiD n lam₁ lamBar μ) (homoMultiV1 n lam₁ lamBar μ)
      (fun l hl ↦ homoMultiW_homoMultiV n lam₁ lamBar μ (mem_Icc.mp hl).1 (mem_Icc.mp hl).2)]
    exact (sum_div_n_cd_eq_iff hn hlam₁ hBar hμ _).mpr rfl
  · have hw2 := homoMultiW_homoMultiV n lam₁ lamBar μ le_rfl (by omega : 2 ≤ n + 1)
    simp only [homoMultiW, Nat.reduceSub, homoMultiVExt_homoMultiV_one, homoMultiC_two,
      homoMultiD_two] at hw2 ⊢; rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hBar.ne'] at hw2
    linear_combination -hw2
  · have hfo := affine_cd_first_order (n := n) (μ := μ) (lam₁ := lam₁) hBar.ne' hi2
      (homoMultiV1 n lam₁ lamBar μ)
    rw [← homoMultiW_homoMultiV n lam₁ lamBar μ (by omega) (by omega),
      ← homoMultiW_homoMultiV n lam₁ lamBar μ hi2 (by omega), sum_congr (s₁ := Icc 2 i) rfl
        fun j hj ↦ by rw [← homoMultiW_homoMultiV n lam₁ lamBar μ (mem_Icc.mp hj).1
          (by have := (mem_Icc.mp hj).2; omega)], sum_weighted_homoMultiW_Icc _ (by omega)] at hfo
    simp only [homoMultiW, Nat.add_sub_cancel] at hfo; linear_combination -hfo
/-- Any solution `\mathbf{v}` satisfies `v_j = \mathrm{homoMultiNextV}\ \mathbf{v}\ j`. -/
theorem homoMultiVExt_eq_homoMultiNextV_of_solution {n : ℕ} {lam₁ lamBar μ : ℝ}
    (hlam₁ : 0 < lam₁) (hBar : 0 < lamBar) (hμ : 0 < μ) {v : Fin (n + 1) → ℝ}
    (hv : IsHomoMultiSHSSolution n lam₁ lamBar μ v) {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    homoMultiVExt v j = homoMultiNextV n lam₁ lamBar μ (homoMultiVExt v) j := by
  have hw0 := (coord_zero_iff_sum_div_n_w (by omega) hμ.ne' v).mp
    ((isHomoMultiSHSSolution_iff_reduced (by omega) lam₁ lamBar μ v).mp hv).1
  rw [sum_div_n_weighted, sum_Icc_split _ (by omega : 2 ≤ j + 1) (by omega : j ≤ n + 1),
    sum_weighted_homoMultiW_Icc v (by omega : 1 ≤ j), add_div, sub_div, ← sum_div_n_weighted,
    sum_weighted_affine (j + 1) (n + 1) (fun l ↦ ((l - 1 : ℕ) : ℝ) / (n : ℝ)) (homoMultiW v)
      (homoMultiA n lam₁ lamBar μ j) (homoMultiB n lam₁ lamBar μ (homoMultiVExt v) j)
      (homoMultiVExt v j) fun l hl ↦ homoMultiW_eq_part2_of_solution hBar.ne' hv hj2
        (by have := (mem_Icc.mp hl).1; omega) (mem_Icc.mp hl).2] at hw0
  unfold homoMultiNextV; rw [eq_div_iff (homoMultiNextV_denom_pos hlam₁ hBar hμ hj2 hjn).ne']
  linear_combination hw0 - (by ring : ((j - 1 : ℕ) : ℝ) * homoMultiVExt v j / n =
    (((j - 1 : ℕ) : ℝ) / n) * homoMultiVExt v j)
/-- Uniqueness of the solution to `IsHomoMultiSHSSolution n lam₁ lamBar μ`. -/
theorem eq_homoMultiV_of_isHomoMultiSHSSolution {n : ℕ} (hn : 1 ≤ n) {lam₁ lamBar μ : ℝ}
    (hlam₁ : 0 < lam₁) (hBar : 0 < lamBar) (hμ : 0 < μ) {v : Fin (n + 1) → ℝ}
    (hv : IsHomoMultiSHSSolution n lam₁ lamBar μ v) : v = homoMultiV n lam₁ lamBar μ := by
  have hw0 := (coord_zero_iff_sum_div_n_w hn hμ.ne' v).mp
    ((isHomoMultiSHSSolution_iff_reduced hn lam₁ lamBar μ v).mp hv).1
  rw [sum_weighted_affine 2 (n + 1) (fun l ↦ ((l - 1 : ℕ) : ℝ) / (n : ℝ)) (homoMultiW v)
    (homoMultiC n lam₁ lamBar μ) (homoMultiD n lam₁ lamBar μ) (homoMultiVExt v 1) fun l hl ↦
      homoMultiW_eq_part1_of_solution hBar.ne' hv (mem_Icc.mp hl).1 (mem_Icc.mp hl).2] at hw0
  have hv1 := (sum_div_n_cd_eq_iff hn hlam₁ hBar hμ _).mp hw0
  have hvext : ∀ i, 1 ≤ i → i ≤ n + 1 → homoMultiVExt v i =
      homoMultiVExt (homoMultiV n lam₁ lamBar μ) i := fun i hi1 hin ↦ by
    have htel := sum_homoMultiW_Icc v hi1; rw [show 1 + 1 = 2 from rfl, sum_congr (s₁ := Icc 2 i)
      rfl fun j hj ↦ by rw [homoMultiW_eq_part1_of_solution hBar.ne' hv (mem_Icc.mp hj).1
        (by have := (mem_Icc.mp hj).2; omega), hv1]] at htel
    rw [homoMultiVExt_homoMultiV n lam₁ lamBar μ hi1 hin]; linarith
  ext k; rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
  · obtain rfl : k = 0 := Fin.ext hk0; simpa using hvext (n + 1) (by omega) le_rfl
  · simpa using hvext (k : ℕ) (Nat.one_le_iff_ne_zero.mpr hk0) (Nat.le_of_lt k.2)
/-- Output formula `\Delta_1 = \frac{1}{n\mu} + \frac{1}{n}\sum_{i=1}^n v_i`. -/
theorem homoMultiAoI_eq_avg {n : ℕ} (hn : 1 ≤ n) {lam₁ lamBar μ : ℝ} (hlam₁ : 0 < lam₁)
    (hBar : 0 < lamBar) (hμ : 0 < μ) : homoMultiAoI n lam₁ lamBar μ =
      1 / ((n : ℝ) * μ) + (∑ l : Fin n, homoMultiV n lam₁ lamBar μ l.succ) / (n : ℝ) := by
  have h0 := ((isHomoMultiSHSSolution_iff_reduced hn lam₁ lamBar μ _).mp
    (isHomoMultiSHSSolution_homoMultiV hn hlam₁ hBar hμ)).1; unfold homoMultiAoI
  apply mul_left_cancel₀ (mul_ne_zero (by positivity : (n : ℝ) ≠ 0) hμ.ne'); rw [h0]; field_simp
/-- Strict positivity of every coordinate of `homoMultiV n lam₁ lamBar μ`. -/
theorem homoMultiV_pos {n : ℕ} (hn : 1 ≤ n) {lam₁ lamBar μ : ℝ} (hlam₁ : 0 < lam₁)
    (hBar : 0 < lamBar) (hμ : 0 < μ) (k : Fin (n + 1)) : 0 < homoMultiV n lam₁ lamBar μ k := by
  have hv := isHomoMultiSHSSolution_homoMultiV hn hlam₁ hBar hμ
  have hp : ∀ i, 1 ≤ i → i ≤ n → 0 < homoMultiVExt (homoMultiV n lam₁ lamBar μ) i := fun i hi hin ↦
    pos_of_step (by rw [homoMultiVExt_homoMultiV_one]; exact homoMultiV1_pos hn hlam₁ hBar hμ)
      (fun m hm1 hmn ih ↦ by
        rw [homoMultiVExt_eq_homoMultiNextV_of_solution hlam₁ hBar hμ hv (by omega) (by omega)]
        exact homoMultiNextV_pos hlam₁ hBar hμ (by omega) (by omega) fun r hr ↦
          ih r (mem_Ico.mp hr).1 (by have := (mem_Ico.mp hr).2; omega)) hi hin
  rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
  · obtain rfl : k = 0 := Fin.ext hk0; rw [← homoMultiAoI_def, homoMultiAoI_eq_avg hn hlam₁ hBar hμ]
    exact add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (sum_nonneg fun l _ ↦ by
      simpa [-Fin.val_succ] using (hp (l.succ : ℕ) (by simp) l.2).le) (by positivity))
  · simpa using hp (k : ℕ) (Nat.one_le_iff_ne_zero.mpr hk0) (Nat.le_of_lt_succ k.2)
/-- Strict positivity of `homoMultiAoI`. -/
theorem homoMultiAoI_pos {n : ℕ} (hn : 1 ≤ n) {lam₁ lamBar μ : ℝ} (hlam₁ : 0 < lam₁)
    (hBar : 0 < lamBar) (hμ : 0 < μ) : 0 < homoMultiAoI n lam₁ lamBar μ :=
  homoMultiV_pos hn hlam₁ hBar hμ 0
/-- `homoMultiV` is a non-negative Yates solution on `homoMultiSHS`. -/
theorem isYatesSolution_homoMultiV {n : ℕ} (hn : 1 ≤ n) {lam₁ lamBar μ : ℝ} (hlam₁ : 0 < lam₁)
    (hBar : 0 < lamBar) (hμ : 0 < μ) : (homoMultiSHS n lam₁ lamBar μ).IsYatesSolution
      (fun _ : Unit ↦ 1) (fun _ ↦ homoMultiV n lam₁ lamBar μ) := by
  rw [SHS.isYatesSolution_def, isYatesBalance_homoMultiSHS_iff]; exact ⟨fun _ k ↦
    (homoMultiV_pos hn hlam₁ hBar hμ k).le, isHomoMultiSHSSolution_homoMultiV hn hlam₁ hBar hμ⟩
/-- Main recursive characterization for the `m`-source `n`-server homogeneous LCFS network. -/
theorem homoMulti_theorem2 {n : ℕ} (hn : 1 ≤ n) {lam₁ lamBar μ : ℝ} (hlam₁ : 0 < lam₁)
    (hBar : 0 < lamBar) (hμ : 0 < μ) :
    IsHomoMultiSHSSolution n lam₁ lamBar μ (homoMultiV n lam₁ lamBar μ) ∧
    (∀ v', IsHomoMultiSHSSolution n lam₁ lamBar μ v' → v' = homoMultiV n lam₁ lamBar μ) ∧
    (∀ k, 0 < homoMultiV n lam₁ lamBar μ k) ∧ (∀ j, 2 ≤ j → j ≤ n →
      homoMultiVExt (homoMultiV n lam₁ lamBar μ) j =
        homoMultiNextV n lam₁ lamBar μ (homoMultiVExt (homoMultiV n lam₁ lamBar μ)) j) ∧
    (homoMultiAoI n lam₁ lamBar μ = 1 / ((n : ℝ) * μ) +
      (∑ l : Fin n, homoMultiV n lam₁ lamBar μ l.succ) / (n : ℝ)) :=
  have hv := isHomoMultiSHSSolution_homoMultiV hn hlam₁ hBar hμ
  ⟨hv, fun _ ↦ eq_homoMultiV_of_isHomoMultiSHSSolution hn hlam₁ hBar hμ,
    homoMultiV_pos hn hlam₁ hBar hμ, fun _ ↦ homoMultiVExt_eq_homoMultiNextV_of_solution hlam₁ hBar
      hμ hv, homoMultiAoI_eq_avg hn hlam₁ hBar hμ⟩
/-- Linear-SHS formulation on `homoMultiSHS` connecting `shsAverageAoI` and `homoMultiAoI`. -/
theorem homoMulti_average_aoi_eq {n : ℕ} (hn : 1 ≤ n) {lam₁ lamBar μ : ℝ} (hlam₁ : 0 < lam₁)
    (hBar : 0 < lamBar) (hμ : 0 < μ) :
    (homoMultiSHS n lam₁ lamBar μ).IsStationaryDist (fun _ : Unit ↦ 1) ∧
    (homoMultiSHS n lam₁ lamBar μ).IsYatesSolution (fun _ ↦ 1) (fun _ ↦ homoMultiV n lam₁ lamBar μ)
      ∧ (∀ v, (homoMultiSHS n lam₁ lamBar μ).IsYatesBalance (fun _ ↦ 1) (fun _ ↦ v) →
        v = homoMultiV n lam₁ lamBar μ) ∧
    shsAverageAoI (fun _ : Unit ↦ homoMultiV n lam₁ lamBar μ) = homoMultiAoI n lam₁ lamBar μ :=
  ⟨isStationaryDist_homoMultiSHS n lam₁ lamBar μ, isYatesSolution_homoMultiV hn hlam₁ hBar hμ,
    fun v hv ↦ eq_homoMultiV_of_isHomoMultiSHSSolution hn hlam₁ hBar hμ
      ((isYatesBalance_homoMultiSHS_iff n lam₁ lamBar μ v).mp hv), shsAverageAoI_unit _⟩
/-- Forward moment-trajectory convergence and average Age of Information for `homoMultiSHS`. -/
theorem homoMulti_trajectory_average_aoi_eq {n : ℕ} (hn : 1 ≤ n) {lam₁ lamBar μ : ℝ}
    (hlam₁ : 0 < lam₁) (hBar : 0 < lamBar) (hμ : 0 < μ) {π : ℝ → Unit → ℝ}
    {v : ℝ → Unit → Fin (n + 1) → ℝ} (hODE : (homoMultiSHS n lam₁ lamBar μ).IsSHSMomentODE π v)
    (hπ_lim : ∀ q, Filter.Tendsto (fun t ↦ π t q) Filter.atTop (nhds 1)) :
    (∀ i, Filter.Tendsto (fun t ↦ v t () i) Filter.atTop (nhds (homoMultiV n lam₁ lamBar μ i))) ∧
    HasEnsembleAverageAoI (fun t ↦ v t () 0) (homoMultiAoI n lam₁ lamBar μ) ∧
    HasTimeAverageAoI (fun t ↦ v t () 0) (homoMultiAoI n lam₁ lamBar μ) := by
  obtain ⟨hπ_stat, hv_sol, _, hshs_aoi⟩ := homoMulti_average_aoi_eq hn hlam₁ hBar hμ
  obtain ⟨_, _, hv_lim, hens, htime⟩ := (homoMultiSHS n lam₁ lamBar μ).yates_shs_average_aoi
    (homoMultiSHS_rate_nonneg n hlam₁.le hBar.le hμ.le) (homoMultiSHS_A_nonneg n lam₁ lamBar μ)
    (homoMultiSHS_b_mul_one_pos n lam₁ lamBar μ) hπ_stat hv_sol hODE hπ_lim
  simp only [Fintype.sum_unique, hshs_aoi] at hens htime; exact ⟨fun i ↦ hv_lim () i, hens, htime⟩
private theorem sum_Icc_two_three (f : ℕ → ℝ) : (∑ j ∈ Icc 2 3, f j) = f 2 + f 3 := by
  rw [show Icc 2 3 = insert 2 {3} from rfl, sum_insert (by decide), sum_singleton]
private theorem sum_Icc_two_four (f : ℕ → ℝ) : (∑ j ∈ Icc 2 4, f j) = f 2 + f 3 + f 4 := by
  rw [Icc_insert_right (by decide), sum_insert (by decide), sum_Icc_two_three]; ring
private theorem homoMultiV1_n3 (a b c : ℝ) : homoMultiV1 3 a b c =
    (1 / (3 * c) - (1 / 3 * homoMultiD 3 a b c 2 + 2 / 3 * homoMultiD 3 a b c 3 +
      homoMultiCDStep 3 a b c 0 (homoMultiD 3 a b c 3) (homoMultiD 3 a b c 2))) /
    (1 / 3 * homoMultiC 3 a b c 2 + 2 / 3 * homoMultiC 3 a b c 3 +
      homoMultiCDStep 3 a b c 0 (homoMultiC 3 a b c 3) (homoMultiC 3 a b c 2)) := by
  unfold homoMultiV1; rw [sum_Icc_two_four, sum_Icc_two_four]; norm_num; rfl
private theorem not_sol_n3 {a : ℝ} (ha : 0 < a) {v : Fin 4 → ℝ} {k : Fin 4}
    (hne : v k ≠ homoMultiV 3 a 1 1 k) : ¬ IsHomoMultiSHSSolution 3 a 1 1 v := fun hs ↦ hne <|
  congr_fun (eq_homoMultiV_of_isHomoMultiSHSSolution (by decide) ha zero_lt_one zero_lt_one hs) k
/-- Benchmark values `(v_0, v_1, v_2, v_3) = (23/19, 28/57, 55/57, 67/57)` at unit rates. -/
theorem homoMultiV_n3_unit_rates :
    homoMultiV1 3 1 1 1 = 28 / 57 ∧ homoMultiV 3 1 1 1 0 = 23 / 19 ∧
    homoMultiV 3 1 1 1 1 = 28 / 57 ∧ homoMultiV 3 1 1 1 2 = 55 / 57 ∧
    homoMultiV 3 1 1 1 3 = 67 / 57 ∧ homoMultiAoI 3 1 1 1 = 23 / 19 := by
  have hv1 : homoMultiV1 3 1 1 1 = 28 / 57 := by norm_num [homoMultiV1_n3, homoMultiC_two,
    homoMultiC_three, homoMultiD_two, homoMultiD_three, homoMultiCDStep]
  have hv0 : homoMultiV 3 1 1 1 0 = 23 / 19 := by
    change homoMultiV1 3 1 1 1 + ∑ j ∈ Icc 2 4, _ = 23 / 19; rw [sum_Icc_two_four, hv1]
    dsimp [homoMultiC, homoMultiD, cdRec, homoMultiCDStep]; norm_num
  refine ⟨hv1, hv0, by unfold homoMultiV; simp [hv1],
    by change homoMultiV1 3 1 1 1 + ∑ j ∈ Icc 2 2, _ = _; rw [hv1]; simp; norm_num, ?_, hv0⟩
  change homoMultiV1 3 1 1 1 + ∑ j ∈ Icc 2 3, _ = 67 / 57; rw [sum_Icc_two_three, hv1]
  norm_num [homoMultiC_two, homoMultiC_three, homoMultiD_two, homoMultiD_three]
/-- State vector for `n = 3` from the literal unshifted recurrence with persistent `a_2, b_2`. -/
noncomputable def homoMultiAlg1LiteralV (a b μ : ℝ) : Fin 4 → ℝ :=
  let v1 := homoMultiV1 3 a b μ; let a3 := 2 / (2 * b) + μ / (2 * b)
  let a4' := 1 / (3 * b) + μ / (3 * b) * 3; let b3 := -1 / (2 * b) - (2 + μ) / (2 * b) * v1
  let a4 := 1 / (3 * b) * a3 + μ / (3 * b) * (1 + 2 * a3)
  let b4 := -1 / (3 * b) + 1 / (3 * b) * b3 + μ / (3 * b) * (-v1 + 2 * b3)
  let v2 := (1 / (3 * μ) + v1 / 3 - (b3 * (2 / 3) + b4)) / (1 / 3 + (a3 * (2 / 3) + a4))
  let v3 := (1 / (3 * μ) + (v1 + v2) / 3 - (-1 / (3 * b) - v2 / (3 * b) +
    μ / (3 * b) * (-v1 - 2 * v2))) / (2 / 3 + a4')
  ![1 / (3 * μ) + (v1 + v2 + v3) / 3, v1, v2, v3]
/-- Average AoI output for `n = 3` produced by `homoMultiAlg1LiteralV`. -/
noncomputable def homoMultiAlg1LiteralAoI (a b c : ℝ) : ℝ := homoMultiAlg1LiteralV a b c 0
/-- State vector for `n = 3` from the literal unshifted recurrence with `a_2 = b_2 = 0`. -/
noncomputable def homoMultiAlg1ZeroInitV (a b μ : ℝ) : Fin 4 → ℝ :=
  let v1 := homoMultiV1 3 a b μ; let v2 := homoMultiAlg1LiteralV a b μ 2
  let v3 := (1 / (3 * μ) + (v1 + v2) / 3 - (-1 / (3 * b) - v2 / (3 * b) -
    μ / (3 * b) * (2 * v2))) / (2 / 3 + 1 / (3 * b) + μ / (3 * b) * 2)
  ![1 / (3 * μ) + (v1 + v2 + v3) / 3, v1, v2, v3]
/-- At unit rates for `n = 3` with persistent `a_2, b_2`, `\Delta_1 = 205/171 \ne 23/19`. -/
theorem homoMultiAlg1Literal_ne_shsSolution_n3 :
    homoMultiAlg1LiteralV 1 1 1 3 = 65 / 57 ∧ homoMultiAlg1LiteralAoI 1 1 1 = 205 / 171 ∧
    homoMultiAlg1LiteralAoI 1 1 1 ≠ homoMultiAoI 3 1 1 1 ∧
    ¬ IsHomoMultiSHSSolution 3 1 1 1 (homoMultiAlg1LiteralV 1 1 1) := by
  have hu := homoMultiV_n3_unit_rates
  have hv : homoMultiAlg1LiteralV 1 1 1 3 = 65 / 57 ∧ homoMultiAlg1LiteralAoI 1 1 1 = 205 / 171 :=
    by simp only [homoMultiAlg1LiteralAoI, homoMultiAlg1LiteralV, Matrix.cons_val_three,
         Matrix.cons_val_zero, hu.1]; norm_num
  exact ⟨hv.1, hv.2, by rw [hv.2, hu.2.2.2.2.2]; norm_num,
    not_sol_n3 zero_lt_one (k := 3) (by rw [hv.1, hu.2.2.2.2.1]; norm_num)⟩
/-- At unit rates for `n = 3` with `a_2 = b_2 = 0` at `j = 3`, `v_3 = 362/285 \ne 67/57`. -/
theorem homoMultiAlg1ZeroInit_ne_shsSolution_n3 :
    homoMultiAlg1ZeroInitV 1 1 1 3 = 362 / 285 ∧ homoMultiAlg1ZeroInitV 1 1 1 0 = 118 / 95 ∧
    homoMultiAlg1ZeroInitV 1 1 1 3 ≠ homoMultiV 3 1 1 1 3 ∧
    homoMultiAlg1ZeroInitV 1 1 1 0 ≠ homoMultiAoI 3 1 1 1 ∧
    ¬ IsHomoMultiSHSSolution 3 1 1 1 (homoMultiAlg1ZeroInitV 1 1 1) := by
  have hu := homoMultiV_n3_unit_rates
  have hv : homoMultiAlg1ZeroInitV 1 1 1 3 = 362 / 285 ∧
      homoMultiAlg1ZeroInitV 1 1 1 0 = 118 / 95 := by
    simp only [homoMultiAlg1ZeroInitV, homoMultiAlg1LiteralV, Matrix.cons_val_three,
      Matrix.cons_val_zero, Matrix.cons_val_two, hu.1]; norm_num
  refine ⟨hv.1, hv.2, ?_, by rw [hv.2, hu.2.2.2.2.2]; norm_num, not_sol_n3 zero_lt_one (k := 3) ?_⟩
    <;> (rw [hv.1, hu.2.2.2.2.1]; norm_num)
/-- At `j = 2` for `n = 3` with `\lambda^{(1)} = 2`, `v_2 = 668/969 \ne 26/51`. -/
theorem homoMultiAlg1Literal_j2_ne_shsSolution_n3 :
    homoMultiV 3 2 1 1 2 = 26 / 51 ∧ homoMultiAlg1LiteralV 2 1 1 2 = 668 / 969 ∧
    homoMultiAlg1LiteralV 2 1 1 2 ≠ homoMultiV 3 2 1 1 2 ∧
    ¬ IsHomoMultiSHSSolution 3 2 1 1 (homoMultiAlg1LiteralV 2 1 1) := by
  have hv1 : homoMultiV1 3 2 1 1 = 11 / 51 := by norm_num [homoMultiV1_n3, homoMultiC_two,
    homoMultiC_three, homoMultiD_two, homoMultiD_three, homoMultiCDStep]
  have hv2 : homoMultiV 3 2 1 1 2 = 26 / 51 := by
    change homoMultiV1 3 2 1 1 + ∑ j ∈ Icc 2 2, _ = 26 / 51; rw [hv1]; simp; norm_num
  have hv2_lit : homoMultiAlg1LiteralV 2 1 1 2 = 668 / 969 := by
    simp only [homoMultiAlg1LiteralV, Matrix.cons_val_two, hv1]; norm_num
  refine ⟨hv2, hv2_lit, ?_, not_sol_n3 (by norm_num) (k := 2) ?_⟩ <;> (rw [hv2_lit, hv2]; norm_num)
end Papers.arxiv_2106_07247
end
