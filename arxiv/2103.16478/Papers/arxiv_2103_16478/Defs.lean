module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sapna Thapar, Deepak Mishra, and Ravikant Saini, "Decoding Orders for Securing Untrusted NOMA",
arXiv:2103.16478 (v1), https://arxiv.org/abs/2103.16478, published in IEEE Networking Letters,
Vol. 3, Issue 1, pp. 27-30 (January 2021), https://doi.org/10.1109/LNET.2021.3051757. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# System Model, Decoding Orders, Secrecy Rates, and Power Allocation (`arXiv:2103.16478v1`)

Core definitions and foundational APIs for the multi-user untrusted downlink power-domain
non-orthogonal multiple access (NOMA) model of Sapna Thapar, Deepak Mishra, and Ravikant Saini,
*Decoding Orders for Securing Untrusted NOMA* (`arXiv:2103.16478v1`, `Letter_Round3.tex`).

## Main declarations

- **Decoding orders and permutation matrices (Section 2.2)**:
  `Papers.arxiv_2103_16478.DecodingOrder`, `Papers.arxiv_2103_16478.DecodingOrder.toMatrix`,
  `Papers.arxiv_2103_16478.decodingOrderEquivColInjectiveMatrix`,
  `Papers.arxiv_2103_16478.decodingOrderEquivColBijectiveMatrix`,
  `Papers.arxiv_2103_16478.conventionalOrder`,
  `Papers.arxiv_2103_16478.IsSecureDecodingOrder`,
  `Papers.arxiv_2103_16478.secureDecodingOrderSet`,
  `Papers.arxiv_2103_16478.IsLastStageDecodingOrder`,
  `Papers.arxiv_2103_16478.favourableDecodingOrderSet`,
  `Papers.arxiv_2103_16478.nonFavourableDecodingOrderSet`.
- **Decoded-before and decoded-after user sets (Section 2.3)**:
  `Papers.arxiv_2103_16478.decodedBefore`, `Papers.arxiv_2103_16478.decodedAfter`,
  `Papers.arxiv_2103_16478.disjoint_decodedBefore_decodedAfter`,
  `Papers.arxiv_2103_16478.decodedBefore_union_decodedAfter`,
  `Papers.arxiv_2103_16478.card_decodedBefore`, `Papers.arxiv_2103_16478.card_decodedAfter`,
  `Papers.arxiv_2103_16478.exists_mem_decodedAfter_notMem_of_symm_lt`,
  `Papers.arxiv_2103_16478.decodedBefore_revPerm`,
  `Papers.arxiv_2103_16478.decodedAfter_revPerm`.
- **Imperfect-SIC SINR, achievable rates, and secrecy rates (Section 2.3)**:
  `Papers.arxiv_2103_16478.interferenceFactor`, `Papers.arxiv_2103_16478.sinr`,
  `Papers.arxiv_2103_16478.dataRate`, `Papers.arxiv_2103_16478.maxEavesdropperRate`,
  `Papers.arxiv_2103_16478.secrecyRate`,
  `Papers.arxiv_2103_16478.secrecyRate_pos_iff_forall_sinr_lt`.
- **Downlink NOMA carrier and Rayleigh channel law (Section 2.1)**:
  `Papers.arxiv_2103_16478.DownlinkNoma`, `Papers.arxiv_2103_16478.IsPhysicalNoma`,
  `Papers.arxiv_2103_16478.pathLossMean`, `Papers.arxiv_2103_16478.rayleighChannelLaw`,
  `Papers.arxiv_2103_16478.hasLaw_norm_sq_rayleighChannelLaw`,
  `Papers.arxiv_2103_16478.integral_norm_sq_rayleighChannelLaw`,
  `Papers.arxiv_2103_16478.hasLaw_norm_rayleighChannelLaw`.
- **Parametric power allocation scheme (Section 4.2)**:
  `Papers.arxiv_2103_16478.paCoeff`, `Papers.arxiv_2103_16478.paCoeff_pos`,
  `Papers.arxiv_2103_16478.sum_paCoeff_eq_one`,
  `Papers.arxiv_2103_16478.paCoeff_strictAnti_of_neg`,
  `Papers.arxiv_2103_16478.paCoeff_strictMono_of_pos`.

## Source correspondence

All references are to `Letter_Round3.tex` (`arXiv:2103.16478v1`):
- Section 2.1 (``): `DownlinkNoma`, `IsPhysicalNoma`, `pathLossMean`,
  `rayleighChannelLaw`, `hasLaw_norm_sq_rayleighChannelLaw`,
  `integral_norm_sq_rayleighChannelLaw`, `hasLaw_norm_rayleighChannelLaw`.
- Section 2.2 (``): `DecodingOrder`, `DecodingOrder.toMatrix`,
  `decodingOrderEquivColInjectiveMatrix`, `decodingOrderEquivColBijectiveMatrix`,
  `conventionalOrder`.
- Section 2.3 (``, ``–``):
  `decodedBefore`, `decodedAfter`, `interferenceFactor`, `sinr`, `dataRate`,
  `maxEavesdropperRate`, `secrecyRate`.
- Section 3.3 (``): `IsSecureDecodingOrder`, `secureDecodingOrderSet`.
- Section 4.1 (``–``):
  `IsLastStageDecodingOrder`, `favourableDecodingOrderSet`, `nonFavourableDecodingOrderSet`.
- Section 4.2 (LPWU / LPSU power allocation): `paCoeff`, `paCoeff_strictAnti_of_neg`,
  `paCoeff_strictMono_of_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_16478

open scoped BigOperators ComplexOrder
open MeasureTheory ProbabilityTheory

/-! ### Decoding Orders and Matrix Representations -/

section DecodingOrders

/-- Collection of successive interference cancellation (SIC) decoding sequences for an `N`-user
downlink NOMA system. `(D m) k = n` means user `m` decodes user `n`'s signal at stage `k`, and
`(D m).symm n` is the stage at which user `m` decodes user `n`. -/
abbrev DecodingOrder (N : ℕ) : Type := Fin N → Equiv.Perm (Fin N)

/-- Matrix representation of a decoding order `D`, whose `(k, m)` entry `D m k` is the user
decoded by user `m` at stage `k`. -/
def DecodingOrder.toMatrix {N : ℕ} (D : DecodingOrder N) : Matrix (Fin N) (Fin N) (Fin N) :=
  Matrix.of fun k m ↦ D m k

/-- Definitional unfolding of `DecodingOrder.toMatrix`. -/
theorem DecodingOrder.toMatrix_def {N : ℕ} (D : DecodingOrder N) :
    D.toMatrix = Matrix.of (fun k m ↦ D m k) := rfl

/-- Entry evaluation of `DecodingOrder.toMatrix` at stage `k` and user `m`. -/
@[simp, grind =]
theorem DecodingOrder.toMatrix_apply {N : ℕ} (D : DecodingOrder N) (k m : Fin N) :
    D.toMatrix k m = D m k := rfl

/-- Every column of `D.toMatrix` is injective across decoding stages. -/
theorem DecodingOrder.toMatrix_col_injective {N : ℕ} (D : DecodingOrder N) (m : Fin N) :
    Function.Injective (fun k ↦ D.toMatrix k m) :=
  (D m).injective

/-- Every column of `D.toMatrix` is bijective across decoding stages. -/
theorem DecodingOrder.toMatrix_col_bijective {N : ℕ} (D : DecodingOrder N) (m : Fin N) :
    Function.Bijective (fun k ↦ D.toMatrix k m) :=
  (D m).bijective

/-- Equivalence between `N`-user decoding orders and `N × N` matrices over `Fin N` with
injective columns. -/
noncomputable def decodingOrderEquivColInjectiveMatrix (N : ℕ) :
    DecodingOrder N ≃
      {M : Matrix (Fin N) (Fin N) (Fin N) // ∀ m, Function.Injective (fun k ↦ M k m)} where
  toFun D := ⟨D.toMatrix, D.toMatrix_col_injective⟩
  invFun M m := Equiv.ofBijective (fun k ↦ M.1 k m) (Finite.injective_iff_bijective.mp (M.2 m))
  left_inv D := funext fun m ↦ by ext k; rfl
  right_inv M := Subtype.ext <| Matrix.ext fun k m ↦ rfl

/-- Evaluating `decodingOrderEquivColInjectiveMatrix` returns the matrix representation
`D.toMatrix`. -/
@[simp]
theorem decodingOrderEquivColInjectiveMatrix_apply (N : ℕ) (D : DecodingOrder N) :
    (decodingOrderEquivColInjectiveMatrix N D : Matrix (Fin N) (Fin N) (Fin N)) = D.toMatrix :=
  rfl

/-- Evaluating the inverse of `decodingOrderEquivColInjectiveMatrix` at column `m` and stage `k`
recovers the `(k, m)` matrix entry. -/
@[simp]
theorem decodingOrderEquivColInjectiveMatrix_symm_apply (N : ℕ)
    (M : {M : Matrix (Fin N) (Fin N) (Fin N) // ∀ m, Function.Injective (fun k ↦ M k m)})
    (m k : Fin N) :
    ((decodingOrderEquivColInjectiveMatrix N).symm M) m k = M.1 k m := rfl

/-- Equivalence between `N`-user decoding orders and `N × N` matrices over `Fin N` with
bijective columns. -/
noncomputable def decodingOrderEquivColBijectiveMatrix (N : ℕ) :
    DecodingOrder N ≃
      {M : Matrix (Fin N) (Fin N) (Fin N) // ∀ m, Function.Bijective (fun k ↦ M k m)} where
  toFun D := ⟨D.toMatrix, D.toMatrix_col_bijective⟩
  invFun M m := Equiv.ofBijective (fun k ↦ M.1 k m) (M.2 m)
  left_inv D := funext fun m ↦ by ext k; rfl
  right_inv M := Subtype.ext <| Matrix.ext fun k m ↦ rfl

/-- Evaluating `decodingOrderEquivColBijectiveMatrix` returns the matrix representation
`D.toMatrix`. -/
@[simp]
theorem decodingOrderEquivColBijectiveMatrix_apply (N : ℕ) (D : DecodingOrder N) :
    (decodingOrderEquivColBijectiveMatrix N D : Matrix (Fin N) (Fin N) (Fin N)) = D.toMatrix :=
  rfl

/-- Evaluating the inverse of `decodingOrderEquivColBijectiveMatrix` at column `m` and stage `k`
recovers the `(k, m)` matrix entry. -/
@[simp]
theorem decodingOrderEquivColBijectiveMatrix_symm_apply (N : ℕ)
    (M : {M : Matrix (Fin N) (Fin N) (Fin N) // ∀ m, Function.Bijective (fun k ↦ M k m)})
    (m k : Fin N) :
    ((decodingOrderEquivColBijectiveMatrix N).symm M) m k = M.1 k m := rfl

/-- Conventional NOMA decoding order extended to all users: every user decodes signals in
ascending order of channel gain strength (from weakest user `Fin.last` to strongest user `0`). -/
def conventionalOrder (N : ℕ) : DecodingOrder N := fun _ ↦ Fin.revPerm

/-- Definitional unfolding of `conventionalOrder`. -/
theorem conventionalOrder_def (N : ℕ) :
    conventionalOrder N = fun _ ↦ Fin.revPerm := rfl

/-- Every user under `conventionalOrder` follows the reverse permutation `Fin.revPerm`. -/
@[simp, grind =]
theorem conventionalOrder_apply (N : ℕ) (m : Fin N) :
    conventionalOrder N m = Fin.revPerm := rfl

/-- The stage permutation `(conventionalOrder N m).symm` equals `Fin.revPerm`. -/
@[simp]
theorem conventionalOrder_symm (N : ℕ) (m : Fin N) :
    (conventionalOrder N m).symm = Fin.revPerm := rfl

/-- A decoding order `D` is secure if every stronger user `m < n` decodes the weaker user `n` at
a strictly earlier stage than the stage at which `n` decodes itself. -/
def IsSecureDecodingOrder {N : ℕ} (D : DecodingOrder N) : Prop :=
  ∀ ⦃m n : Fin N⦄, m < n → (D m).symm n < (D n).symm n

/-- Definitional characterization of `IsSecureDecodingOrder`. -/
theorem isSecureDecodingOrder_def {N : ℕ} (D : DecodingOrder N) :
    IsSecureDecodingOrder D ↔ ∀ ⦃m n : Fin N⦄, m < n → (D m).symm n < (D n).symm n := Iff.rfl

/-- Stage-based characterization of `IsSecureDecodingOrder`: whenever `m < n`, `D n k = n`, and
`D m k' = n`, the stronger user's decoding stage satisfies `k' < k`. -/
theorem isSecureDecodingOrder_iff_stages {N : ℕ} (D : DecodingOrder N) :
    IsSecureDecodingOrder D ↔
      ∀ ⦃m n k k' : Fin N⦄, m < n → D n k = n → D m k' = n → k' < k := by
  constructor
  · intro hD m n k k' hmn hk hk'
    have h1 : (D n).symm n = k := (D n).symm_apply_eq.mpr hk.symm
    have h2 : (D m).symm n = k' := (D m).symm_apply_eq.mpr hk'.symm
    rw [← h1, ← h2]
    exact hD hmn
  · intro h m n hmn
    exact h hmn ((D n).apply_symm_apply n) ((D m).apply_symm_apply n)

/-- Decidability of `IsSecureDecodingOrder` on finite user sets. -/
instance instDecidablePredIsSecureDecodingOrder {N : ℕ} :
    DecidablePred (@IsSecureDecodingOrder N) := fun D ↦
  decidable_of_iff (∀ m n : Fin N, m < n → (D m).symm n < (D n).symm n)
    ⟨fun h _ _ hmn ↦ h _ _ hmn, fun h _ _ hmn ↦ h hmn⟩

/-- The finite set of all secure decoding orders for an `N`-user system. -/
def secureDecodingOrderSet (N : ℕ) : Finset (DecodingOrder N) :=
  Finset.univ.filter IsSecureDecodingOrder

/-- Membership characterization for `secureDecodingOrderSet`. -/
@[simp, grind =]
theorem mem_secureDecodingOrderSet_iff {N : ℕ} (D : DecodingOrder N) :
    D ∈ secureDecodingOrderSet N ↔ IsSecureDecodingOrder D := by
  simp [secureDecodingOrderSet]

/-- A decoding order is a last-stage (favourable) decoding order if every user decodes all other
users strictly before decoding its own signal. -/
def IsLastStageDecodingOrder {N : ℕ} (D : DecodingOrder N) : Prop :=
  ∀ n j : Fin N, j ≠ n → (D n).symm j < (D n).symm n

/-- Definitional characterization of `IsLastStageDecodingOrder`. -/
theorem isLastStageDecodingOrder_def {N : ℕ} (D : DecodingOrder N) :
    IsLastStageDecodingOrder D ↔ ∀ n j : Fin N, j ≠ n → (D n).symm j < (D n).symm n := Iff.rfl

/-- For a nonempty `(n + 1)`-user system, a decoding order is last-stage if and only if every
user `m` decodes itself at the final stage `Fin.last n`. -/
theorem isLastStageDecodingOrder_iff_apply_last {n : ℕ} (D : DecodingOrder (n + 1)) :
    IsLastStageDecodingOrder D ↔ ∀ m : Fin (n + 1), D m (Fin.last n) = m := by
  constructor
  · intro hD m
    by_contra hne
    have hlt := hD m (D m (Fin.last n)) hne
    rw [(D m).symm_apply_apply (Fin.last n)] at hlt
    exact absurd (Fin.le_last ((D m).symm m)) (not_le_of_gt hlt)
  · intro h m j hne
    have hm : (D m).symm m = Fin.last n := (D m).symm_apply_eq.mpr (h m).symm
    have hneq : (D m).symm j ≠ (D m).symm m := (D m).symm.injective.ne hne
    exact lt_of_le_of_ne ((Fin.le_last _).trans_eq hm.symm) hneq

/-- Every last-stage decoding order is a secure decoding order. -/
theorem IsLastStageDecodingOrder.isSecureDecodingOrder {N : ℕ} {D : DecodingOrder N}
    (hD : IsLastStageDecodingOrder D) : IsSecureDecodingOrder D := by
  intro m n hmn
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos m).ne'
  subst hk
  have hn_last : (D n).symm n = Fin.last k :=
    (D n).symm_apply_eq.mpr ((isLastStageDecodingOrder_iff_apply_last D).mp hD n).symm
  have hm_lt : (D m).symm n < (D m).symm m := hD m n hmn.ne'
  exact lt_of_lt_of_le hm_lt (hn_last ▸ Fin.le_last _)

/-- Decidability of `IsLastStageDecodingOrder` on finite user sets. -/
instance instDecidablePredIsLastStageDecodingOrder {N : ℕ} :
    DecidablePred (@IsLastStageDecodingOrder N) := fun D ↦
  inferInstanceAs (Decidable (∀ n j : Fin N, j ≠ n → (D n).symm j < (D n).symm n))

/-- The finite set of favourable (last-stage) secure decoding orders for an `N`-user system. -/
def favourableDecodingOrderSet (N : ℕ) : Finset (DecodingOrder N) :=
  Finset.univ.filter IsLastStageDecodingOrder

/-- Membership characterization for `favourableDecodingOrderSet`. -/
@[simp, grind =]
theorem mem_favourableDecodingOrderSet_iff {N : ℕ} (D : DecodingOrder N) :
    D ∈ favourableDecodingOrderSet N ↔ IsLastStageDecodingOrder D := by
  simp [favourableDecodingOrderSet]

/-- Every favourable decoding order lies in `secureDecodingOrderSet`. -/
theorem favourableDecodingOrderSet_subset_secureDecodingOrderSet (N : ℕ) :
    favourableDecodingOrderSet N ⊆ secureDecodingOrderSet N := by
  intro D hD
  simp only [mem_favourableDecodingOrderSet_iff, mem_secureDecodingOrderSet_iff] at hD ⊢
  exact hD.isSecureDecodingOrder

/-- The finite set of non-favourable secure decoding orders, i.e., secure decoding orders in
which not every user decodes its own signal at the last stage. -/
def nonFavourableDecodingOrderSet (N : ℕ) : Finset (DecodingOrder N) :=
  secureDecodingOrderSet N \ favourableDecodingOrderSet N

/-- Membership characterization for `nonFavourableDecodingOrderSet`. -/
@[simp, grind =]
theorem mem_nonFavourableDecodingOrderSet_iff {N : ℕ} (D : DecodingOrder N) :
    D ∈ nonFavourableDecodingOrderSet N ↔
      IsSecureDecodingOrder D ∧ ¬ IsLastStageDecodingOrder D := by
  simp [nonFavourableDecodingOrderSet]

/-- Every non-favourable secure decoding order lies in `secureDecodingOrderSet`. -/
theorem nonFavourableDecodingOrderSet_subset_secureDecodingOrderSet (N : ℕ) :
    nonFavourableDecodingOrderSet N ⊆ secureDecodingOrderSet N :=
  Finset.sdiff_subset

/-- The favourable and non-favourable subsets of `secureDecodingOrderSet` are disjoint. -/
theorem disjoint_favourableDecodingOrderSet_nonFavourableDecodingOrderSet (N : ℕ) :
    Disjoint (favourableDecodingOrderSet N) (nonFavourableDecodingOrderSet N) :=
  disjoint_sdiff_self_right

/-- The favourable and non-favourable subsets partition `secureDecodingOrderSet`. -/
theorem favourableDecodingOrderSet_union_nonFavourableDecodingOrderSet (N : ℕ) :
    favourableDecodingOrderSet N ∪ nonFavourableDecodingOrderSet N =
      secureDecodingOrderSet N :=
  Finset.union_sdiff_of_subset (favourableDecodingOrderSet_subset_secureDecodingOrderSet N)

end DecodingOrders

/-! ### Decoded-Before and Decoded-After Sets -/

section DecodedSets

/-- The finite set of user indices decoded strictly before user `n` under SIC permutation `d`. -/
def decodedBefore {N : ℕ} (d : Equiv.Perm (Fin N)) (n : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ d.symm i < d.symm n

/-- Definitional unfolding of `decodedBefore`. -/
theorem decodedBefore_def {N : ℕ} (d : Equiv.Perm (Fin N)) (n : Fin N) :
    decodedBefore d n = Finset.univ.filter (fun i ↦ d.symm i < d.symm n) := rfl

/-- Membership characterization for `decodedBefore`. -/
@[simp, grind =]
theorem mem_decodedBefore_iff {N : ℕ} {d : Equiv.Perm (Fin N)} {n i : Fin N} :
    i ∈ decodedBefore d n ↔ d.symm i < d.symm n := by
  simp [decodedBefore]

/-- A user does not belong to its own `decodedBefore` set. -/
theorem notMem_decodedBefore_self {N : ℕ} (d : Equiv.Perm (Fin N)) (n : Fin N) :
    n ∉ decodedBefore d n := by
  simp

/-- The finite set of user indices decoded strictly after user `n` under SIC permutation `d`. -/
def decodedAfter {N : ℕ} (d : Equiv.Perm (Fin N)) (n : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ d.symm n < d.symm j

/-- Definitional unfolding of `decodedAfter`. -/
theorem decodedAfter_def {N : ℕ} (d : Equiv.Perm (Fin N)) (n : Fin N) :
    decodedAfter d n = Finset.univ.filter (fun j ↦ d.symm n < d.symm j) := rfl

/-- Membership characterization for `decodedAfter`. -/
@[simp, grind =]
theorem mem_decodedAfter_iff {N : ℕ} {d : Equiv.Perm (Fin N)} {n j : Fin N} :
    j ∈ decodedAfter d n ↔ d.symm n < d.symm j := by
  simp [decodedAfter]

/-- A user does not belong to its own `decodedAfter` set. -/
theorem notMem_decodedAfter_self {N : ℕ} (d : Equiv.Perm (Fin N)) (n : Fin N) :
    n ∉ decodedAfter d n := by
  simp

/-- The sets `decodedBefore d n` and `decodedAfter d n` are disjoint. -/
theorem disjoint_decodedBefore_decodedAfter {N : ℕ} (d : Equiv.Perm (Fin N)) (n : Fin N) :
    Disjoint (decodedBefore d n) (decodedAfter d n) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [mem_decodedBefore_iff, mem_decodedAfter_iff] at hi₁ hi₂
  exact lt_asymm hi₁ hi₂

/-- The union of `decodedBefore d n` and `decodedAfter d n` equals all users other than `n`. -/
theorem decodedBefore_union_decodedAfter {N : ℕ} (d : Equiv.Perm (Fin N)) (n : Fin N) :
    decodedBefore d n ∪ decodedAfter d n = Finset.univ.erase n := by
  ext i
  simp only [Finset.mem_union, mem_decodedBefore_iff, mem_decodedAfter_iff, Finset.mem_erase,
    Finset.mem_univ, and_true]
  rw [← d.symm.injective.ne_iff, ne_iff_lt_or_gt]

/-- The cardinality of `decodedBefore d n` equals the stage index `(d.symm n : ℕ)`. -/
theorem card_decodedBefore {N : ℕ} (d : Equiv.Perm (Fin N)) (n : Fin N) :
    (decodedBefore d n).card = (d.symm n : ℕ) := by
  have hbij : (decodedBefore d n).card = (Finset.Iio (d.symm n)).card := by
    refine Finset.card_bij (fun i _ ↦ d.symm i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ d.symm.injective h) (fun k hk ↦ ?_)
    · simp only [mem_decodedBefore_iff] at hi
      exact Finset.mem_Iio.mpr hi
    · refine ⟨d k, ?_, d.symm_apply_apply k⟩
      simp only [mem_decodedBefore_iff, Equiv.symm_apply_apply]
      exact Finset.mem_Iio.mp hk
  rw [hbij, Fin.card_Iio]

/-- The cardinality of `decodedAfter d n` equals `N - 1 - (d.symm n : ℕ)`. -/
theorem card_decodedAfter {N : ℕ} (d : Equiv.Perm (Fin N)) (n : Fin N) :
    (decodedAfter d n).card = N - 1 - (d.symm n : ℕ) := by
  have hsum : (decodedBefore d n).card + (decodedAfter d n).card =
      (Finset.univ.erase n).card := by
    rw [← Finset.card_union_of_disjoint (disjoint_decodedBefore_decodedAfter d n),
      decodedBefore_union_decodedAfter]
  rw [card_decodedBefore, Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_fin] at hsum
  omega

/-- Decoding `n` at a strictly earlier stage under `d₁` than under `d₂` yields strictly more
users in `decodedAfter d₁ n` than in `decodedAfter d₂ n`. -/
theorem card_decodedAfter_gt_of_symm_lt {N : ℕ} {d₁ d₂ : Equiv.Perm (Fin N)} {n : Fin N}
    (h : d₁.symm n < d₂.symm n) :
    (decodedAfter d₂ n).card < (decodedAfter d₁ n).card := by
  rw [card_decodedAfter, card_decodedAfter]
  have hlt : (d₁.symm n : ℕ) < (d₂.symm n : ℕ) := h
  have hbound : (d₂.symm n : ℕ) < N := (d₂.symm n).isLt
  omega

/-- If `d₁` decodes `n` strictly earlier than `d₂`, then some user is decoded after `n` under
`d₁` but not under `d₂`. -/
theorem exists_mem_decodedAfter_notMem_of_symm_lt {N : ℕ} {d₁ d₂ : Equiv.Perm (Fin N)} {n : Fin N}
    (h : d₁.symm n < d₂.symm n) :
    ∃ j ∈ decodedAfter d₁ n, j ∉ decodedAfter d₂ n := by
  by_contra! hsub
  exact absurd (Finset.card_le_card hsub) (not_le_of_gt (card_decodedAfter_gt_of_symm_lt h))

/-- Under the reverse (conventional) permutation, `decodedBefore Fin.revPerm n` consists of all
weaker users `i > n`. -/
@[simp]
theorem decodedBefore_revPerm {N : ℕ} (n : Fin N) :
    decodedBefore Fin.revPerm n = Finset.Ioi n := by
  ext i
  simp [Fin.rev_lt_rev]

/-- Under the reverse (conventional) permutation, `decodedAfter Fin.revPerm n` consists of all
stronger users `j < n`. -/
@[simp]
theorem decodedAfter_revPerm {N : ℕ} (n : Fin N) :
    decodedAfter Fin.revPerm n = Finset.Iio n := by
  ext j
  simp [Fin.rev_lt_rev]

end DecodedSets

/-! ### SINR, Data Rate, and Secrecy Rate -/

section Rates

/-- Effective interference power-allocation factor experienced when decoding user `n` under
permutation `d` with imperfect-SIC residual factor `ζ`. -/
noncomputable def interferenceFactor {N : ℕ} (α : Fin N → ℝ) (ζ : ℝ) (d : Equiv.Perm (Fin N))
    (n : Fin N) : ℝ :=
  ζ * (∑ i ∈ decodedBefore d n, α i) + ∑ j ∈ decodedAfter d n, α j

/-- Definitional unfolding of `interferenceFactor`. -/
theorem interferenceFactor_def {N : ℕ} (α : Fin N → ℝ) (ζ : ℝ) (d : Equiv.Perm (Fin N))
    (n : Fin N) :
    interferenceFactor α ζ d n =
      ζ * (∑ i ∈ decodedBefore d n, α i) + ∑ j ∈ decodedAfter d n, α j := rfl

/-- `interferenceFactor` is nonnegative when power allocation coefficients and `ζ` are
nonnegative. -/
theorem interferenceFactor_nonneg {N : ℕ} {α : Fin N → ℝ} {ζ : ℝ} (hα : ∀ i, 0 ≤ α i)
    (hζ : 0 ≤ ζ) (d : Equiv.Perm (Fin N)) (n : Fin N) :
    0 ≤ interferenceFactor α ζ d n := by
  rw [interferenceFactor_def]
  exact add_nonneg (mul_nonneg hζ (Finset.sum_nonneg fun i _ ↦ hα i))
    (Finset.sum_nonneg fun j _ ↦ hα j)

/-- For `ζ ≤ 1` and nonnegative power allocation coefficients, `interferenceFactor α ζ d n` is
bounded above by the sum of all other users' power allocation coefficients. -/
theorem interferenceFactor_le_sum_erase {N : ℕ} {α : Fin N → ℝ} {ζ : ℝ} (hα : ∀ i, 0 ≤ α i)
    (hζ : ζ ≤ 1) (d : Equiv.Perm (Fin N)) (n : Fin N) :
    interferenceFactor α ζ d n ≤ ∑ i ∈ Finset.univ.erase n, α i := by
  rw [interferenceFactor_def]
  have hsum_nonneg : 0 ≤ ∑ i ∈ decodedBefore d n, α i := Finset.sum_nonneg fun i _ ↦ hα i
  calc
    ζ * (∑ i ∈ decodedBefore d n, α i) + ∑ j ∈ decodedAfter d n, α j
      ≤ 1 * (∑ i ∈ decodedBefore d n, α i) + ∑ j ∈ decodedAfter d n, α j := by
        gcongr
    _ = ∑ i ∈ decodedBefore d n ∪ decodedAfter d n, α i := by
        rw [one_mul, Finset.sum_union (disjoint_decodedBefore_decodedAfter d n)]
    _ = ∑ i ∈ Finset.univ.erase n, α i := by
        rw [decodedBefore_union_decodedAfter]

/-- Signal-to-interference-plus-noise ratio when user `m` decodes user `n`'s signal under
decoding order `D`, channel power gains `g`, power allocation `α`, imperfect-SIC factor `ζ`, and
transmit SNR `ρₜ`. -/
noncomputable def sinr {N : ℕ} (g α : Fin N → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder N)
    (n m : Fin N) : ℝ :=
  (α n * g m) / (interferenceFactor α ζ (D m) n * g m + 1 / ρₜ)

/-- Definitional unfolding of `sinr`. -/
theorem sinr_def {N : ℕ} (g α : Fin N → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder N) (n m : Fin N) :
    sinr g α ζ ρₜ D n m = (α n * g m) / (interferenceFactor α ζ (D m) n * g m + 1 / ρₜ) := rfl

/-- `sinr` is nonnegative when channel power gains, power allocations, `ζ`, and transmit SNR
are nonnegative. -/
theorem sinr_nonneg {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ} (hg : ∀ k, 0 ≤ g k)
    (hα : ∀ k, 0 ≤ α k) (hζ : 0 ≤ ζ) (hρ : 0 ≤ ρₜ) (D : DecodingOrder N) (n m : Fin N) :
    0 ≤ sinr g α ζ ρₜ D n m := by
  rw [sinr_def]
  exact div_nonneg (mul_nonneg (hα n) (hg m))
    (add_nonneg (mul_nonneg (interferenceFactor_nonneg hα hζ (D m) n) (hg m))
      (one_div_nonneg.mpr hρ))

/-- `sinr` is strictly positive when `0 < g m`, `0 < α n`, `0 < ρₜ`, and the remaining power
allocations and `ζ` are nonnegative. -/
theorem sinr_pos {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ} {n m : Fin N} (hg : 0 < g m)
    (hα : ∀ k, 0 ≤ α k) (hαn : 0 < α n) (hζ : 0 ≤ ζ) (hρ : 0 < ρₜ) (D : DecodingOrder N) :
    0 < sinr g α ζ ρₜ D n m := by
  rw [sinr_def]
  have hden : 0 < interferenceFactor α ζ (D m) n * g m + 1 / ρₜ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (interferenceFactor_nonneg hα hζ (D m) n) hg.le)
      (one_div_pos.mpr hρ)
  exact div_pos (mul_pos hαn hg) hden

/-- Achievable base-2 data rate when user `m` decodes user `n` under decoding order `D`. -/
noncomputable def dataRate {N : ℕ} (g α : Fin N → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder N)
    (n m : Fin N) : ℝ :=
  Real.logb 2 (1 + sinr g α ζ ρₜ D n m)

/-- Definitional unfolding of `dataRate`. -/
theorem dataRate_def {N : ℕ} (g α : Fin N → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder N) (n m : Fin N) :
    dataRate g α ζ ρₜ D n m = Real.logb 2 (1 + sinr g α ζ ρₜ D n m) := rfl

/-- `dataRate` is nonnegative whenever the corresponding `sinr` is nonnegative. -/
theorem dataRate_nonneg {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ} {D : DecodingOrder N}
    {n m : Fin N} (h : 0 ≤ sinr g α ζ ρₜ D n m) :
    0 ≤ dataRate g α ζ ρₜ D n m := by
  rw [dataRate_def]
  exact Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right h)

/-- Strict monotonicity equivalence between `dataRate` and `sinr` on the physical nonnegative
domain `0 ≤ sinr`. -/
theorem dataRate_lt_dataRate_iff {N₁ N₂ : ℕ} {g₁ α₁ : Fin N₁ → ℝ} {ζ₁ ρ₁ : ℝ}
    {D₁ : DecodingOrder N₁} {n₁ m₁ : Fin N₁} {g₂ α₂ : Fin N₂ → ℝ} {ζ₂ ρ₂ : ℝ}
    {D₂ : DecodingOrder N₂} {n₂ m₂ : Fin N₂}
    (h₁ : 0 ≤ sinr g₁ α₁ ζ₁ ρ₁ D₁ n₁ m₁) (h₂ : 0 ≤ sinr g₂ α₂ ζ₂ ρ₂ D₂ n₂ m₂) :
    dataRate g₁ α₁ ζ₁ ρ₁ D₁ n₁ m₁ < dataRate g₂ α₂ ζ₂ ρ₂ D₂ n₂ m₂ ↔
      sinr g₁ α₁ ζ₁ ρ₁ D₁ n₁ m₁ < sinr g₂ α₂ ζ₂ ρ₂ D₂ n₂ m₂ := by
  rw [dataRate_def, dataRate_def,
    Real.logb_lt_logb_iff (by norm_num) (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- Monotonicity equivalence between `dataRate` and `sinr` on the physical nonnegative domain
`0 ≤ sinr`. -/
theorem dataRate_le_dataRate_iff {N₁ N₂ : ℕ} {g₁ α₁ : Fin N₁ → ℝ} {ζ₁ ρ₁ : ℝ}
    {D₁ : DecodingOrder N₁} {n₁ m₁ : Fin N₁} {g₂ α₂ : Fin N₂ → ℝ} {ζ₂ ρ₂ : ℝ}
    {D₂ : DecodingOrder N₂} {n₂ m₂ : Fin N₂}
    (h₁ : 0 ≤ sinr g₁ α₁ ζ₁ ρ₁ D₁ n₁ m₁) (h₂ : 0 ≤ sinr g₂ α₂ ζ₂ ρ₂ D₂ n₂ m₂) :
    dataRate g₁ α₁ ζ₁ ρ₁ D₁ n₁ m₁ ≤ dataRate g₂ α₂ ζ₂ ρ₂ D₂ n₂ m₂ ↔
      sinr g₁ α₁ ζ₁ ρ₁ D₁ n₁ m₁ ≤ sinr g₂ α₂ ζ₂ ρ₂ D₂ n₂ m₂ := by
  rw [dataRate_def, dataRate_def,
    Real.logb_le_logb (by norm_num) (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- Maximum achievable data rate at which any untrusted user `m ≠ n` can decode user `n`'s signal
(guarded by nonemptiness, defaulting to `0` when `N ≤ 1`). -/
noncomputable def maxEavesdropperRate {N : ℕ} (g α : Fin N → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder N)
    (n : Fin N) : ℝ :=
  if h : (Finset.univ.erase n).Nonempty then
    (Finset.univ.erase n).sup' h (fun m ↦ dataRate g α ζ ρₜ D n m)
  else 0

/-- Definitional unfolding of `maxEavesdropperRate`. -/
theorem maxEavesdropperRate_def {N : ℕ} (g α : Fin N → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder N)
    (n : Fin N) :
    maxEavesdropperRate g α ζ ρₜ D n =
      if h : (Finset.univ.erase n).Nonempty then
        (Finset.univ.erase n).sup' h (fun m ↦ dataRate g α ζ ρₜ D n m)
      else 0 := rfl

/-- When `2 ≤ N`, `maxEavesdropperRate` equals the finite supremum over `Finset.univ.erase n`. -/
theorem maxEavesdropperRate_eq_sup' {N : ℕ} (hN : 2 ≤ N) (g α : Fin N → ℝ) (ζ ρₜ : ℝ)
    (D : DecodingOrder N) (n : Fin N) :
    maxEavesdropperRate g α ζ ρₜ D n =
      (Finset.univ.erase n).sup'
        (by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_fin]
          omega)
        (fun m ↦ dataRate g α ζ ρₜ D n m) := by
  rw [maxEavesdropperRate_def]
  split_ifs with hne
  · rfl
  · exfalso
    apply hne
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_fin]
    omega

/-- Achievable secrecy rate of user `n` against all other untrusted users `m ≠ n`. -/
noncomputable def secrecyRate {N : ℕ} (g α : Fin N → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder N)
    (n : Fin N) : ℝ :=
  max 0 (dataRate g α ζ ρₜ D n n - maxEavesdropperRate g α ζ ρₜ D n)

/-- Definitional unfolding of `secrecyRate`. -/
theorem secrecyRate_def {N : ℕ} (g α : Fin N → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder N) (n : Fin N) :
    secrecyRate g α ζ ρₜ D n =
      max 0 (dataRate g α ζ ρₜ D n n - maxEavesdropperRate g α ζ ρₜ D n) := rfl

/-- `secrecyRate` is always nonnegative. -/
theorem secrecyRate_nonneg {N : ℕ} (g α : Fin N → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder N)
    (n : Fin N) :
    0 ≤ secrecyRate g α ζ ρₜ D n :=
  le_max_left 0 _

/-- For `2 ≤ N`, `secrecyRate` vanishes if and only if some other user `m ≠ n` achieves at least
as high a data rate for user `n`'s signal as user `n` itself. -/
theorem secrecyRate_eq_zero_iff {N : ℕ} (hN : 2 ≤ N) {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {D : DecodingOrder N} {n : Fin N} :
    secrecyRate g α ζ ρₜ D n = 0 ↔
      ∃ m : Fin N, m ≠ n ∧ dataRate g α ζ ρₜ D n n ≤ dataRate g α ζ ρₜ D n m := by
  rw [secrecyRate_def, max_eq_left_iff, sub_nonpos, maxEavesdropperRate_eq_sup' hN,
    Finset.le_sup'_iff]
  constructor
  · rintro ⟨m, hm, hle⟩
    exact ⟨m, (Finset.mem_erase.mp hm).1, hle⟩
  · rintro ⟨m, hm, hle⟩
    exact ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩, hle⟩

/-- For `2 ≤ N`, `secrecyRate` is strictly positive if and only if user `n` achieves strictly
higher data rate for its own signal than every other user `m ≠ n`. -/
theorem secrecyRate_pos_iff_forall_dataRate_lt {N : ℕ} (hN : 2 ≤ N) {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {D : DecodingOrder N} {n : Fin N} :
    0 < secrecyRate g α ζ ρₜ D n ↔
      ∀ m : Fin N, m ≠ n → dataRate g α ζ ρₜ D n m < dataRate g α ζ ρₜ D n n := by
  rw [secrecyRate_def, lt_max_iff, lt_self_iff_false, false_or, sub_pos,
    maxEavesdropperRate_eq_sup' hN, Finset.sup'_lt_iff]
  constructor
  · intro h m hm
    exact h m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
  · intro h m hm
    exact h m (Finset.mem_erase.mp hm).1

/-- For `2 ≤ N` and nonnegative SINRs, `secrecyRate` is strictly positive if and only if user
`n` achieves strictly higher SINR for its own signal than every other user `m ≠ n`. -/
theorem secrecyRate_pos_iff_forall_sinr_lt {N : ℕ} (hN : 2 ≤ N) {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {D : DecodingOrder N} {n : Fin N} (hsinr : ∀ m : Fin N, 0 ≤ sinr g α ζ ρₜ D n m) :
    0 < secrecyRate g α ζ ρₜ D n ↔
      ∀ m : Fin N, m ≠ n → sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n := by
  rw [secrecyRate_pos_iff_forall_dataRate_lt hN]
  refine forall₂_congr fun m _ ↦ ?_
  exact dataRate_lt_dataRate_iff (hsinr m) (hsinr n)

end Rates

/-! ### Downlink NOMA Carrier and Rayleigh Fading Law -/

section SystemModel

/-- Data carrier for an `N`-user downlink power-domain NOMA system with imperfect SIC, bundling
channel coefficients, power allocation coefficients, total transmit power, noise variance, and
residual interference factor. -/
@[ext]
structure DownlinkNoma (N : ℕ) where
  /-- Complex channel gain coefficients `hₙ` between the base station and users `n`. -/
  channelGain : Fin N → ℂ
  /-- Power allocation coefficients `αₙ` representing fractions of total transmit power. -/
  powerAlloc : Fin N → ℝ
  /-- Total base-station transmission power `Pₜ`. -/
  txPower : ℝ
  /-- Additive white Gaussian noise variance `σ²` at each receiver. -/
  noiseVar : ℝ
  /-- Residual interference factor `ζ` modeling imperfect SIC. -/
  sicFactor : ℝ

/-- Squared channel gain `|hₙ|²` of user `n` in a `DownlinkNoma` configuration. -/
noncomputable def DownlinkNoma.gainSq {N : ℕ} (C : DownlinkNoma N) (n : Fin N) : ℝ :=
  ‖C.channelGain n‖ ^ 2

/-- Definitional unfolding of `DownlinkNoma.gainSq`. -/
theorem DownlinkNoma.gainSq_def {N : ℕ} (C : DownlinkNoma N) (n : Fin N) :
    C.gainSq n = ‖C.channelGain n‖ ^ 2 := rfl

/-- Base-station transmit signal-to-noise ratio `ρₜ = Pₜ / σ²`. -/
noncomputable def DownlinkNoma.snr {N : ℕ} (C : DownlinkNoma N) : ℝ :=
  C.txPower / C.noiseVar

/-- Definitional unfolding of `DownlinkNoma.snr`. -/
theorem DownlinkNoma.snr_def {N : ℕ} (C : DownlinkNoma N) :
    C.snr = C.txPower / C.noiseVar := rfl

/-- SINR when user `m` decodes user `n` in configuration `C` under decoding order `D`. -/
noncomputable def DownlinkNoma.sinr {N : ℕ} (C : DownlinkNoma N) (D : DecodingOrder N)
    (n m : Fin N) : ℝ :=
  Papers.arxiv_2103_16478.sinr C.gainSq C.powerAlloc C.sicFactor C.snr D n m

/-- Definitional unfolding of `DownlinkNoma.sinr`. -/
theorem DownlinkNoma.sinr_def {N : ℕ} (C : DownlinkNoma N) (D : DecodingOrder N) (n m : Fin N) :
    C.sinr D n m =
      Papers.arxiv_2103_16478.sinr C.gainSq C.powerAlloc C.sicFactor C.snr D n m := rfl

/-- Achievable data rate when user `m` decodes user `n` in configuration `C` under decoding
order `D`. -/
noncomputable def DownlinkNoma.dataRate {N : ℕ} (C : DownlinkNoma N) (D : DecodingOrder N)
    (n m : Fin N) : ℝ :=
  Papers.arxiv_2103_16478.dataRate C.gainSq C.powerAlloc C.sicFactor C.snr D n m

/-- Definitional unfolding of `DownlinkNoma.dataRate`. -/
theorem DownlinkNoma.dataRate_def {N : ℕ} (C : DownlinkNoma N) (D : DecodingOrder N)
    (n m : Fin N) :
    C.dataRate D n m =
      Papers.arxiv_2103_16478.dataRate C.gainSq C.powerAlloc C.sicFactor C.snr D n m := rfl

/-- Achievable secrecy rate of user `n` in configuration `C` under decoding order `D`. -/
noncomputable def DownlinkNoma.secrecyRate {N : ℕ} (C : DownlinkNoma N) (D : DecodingOrder N)
    (n : Fin N) : ℝ :=
  Papers.arxiv_2103_16478.secrecyRate C.gainSq C.powerAlloc C.sicFactor C.snr D n

/-- Definitional unfolding of `DownlinkNoma.secrecyRate`. -/
theorem DownlinkNoma.secrecyRate_def {N : ℕ} (C : DownlinkNoma N) (D : DecodingOrder N)
    (n : Fin N) :
    C.secrecyRate D n =
      Papers.arxiv_2103_16478.secrecyRate C.gainSq C.powerAlloc C.sicFactor C.snr D n := rfl

/-- Physical validity conditions on a `DownlinkNoma` configuration: strictly decreasing sorted
channel power gains, nonzero channels, positive normalized power allocation, positive transmit
power and noise variance, and residual SIC factor in `[0, 1]`. -/
class IsPhysicalNoma {N : ℕ} (C : DownlinkNoma N) : Prop where
  /-- Channel power gains are strictly decreasing with user index. -/
  channelGain_gainSq_strictAnti : StrictAnti (fun n ↦ ‖C.channelGain n‖ ^ 2)
  /-- Every user's complex channel gain is nonzero. -/
  channelGain_ne_zero : ∀ n, C.channelGain n ≠ 0
  /-- Every user receives a strictly positive power allocation fraction. -/
  powerAlloc_pos : ∀ n, 0 < C.powerAlloc n
  /-- Power allocation coefficients sum to `1`. -/
  powerAlloc_sum : ∑ n, C.powerAlloc n = 1
  /-- Base-station transmit power is strictly positive. -/
  txPower_pos : 0 < C.txPower
  /-- Receiver noise variance is strictly positive. -/
  noiseVar_pos : 0 < C.noiseVar
  /-- Residual SIC factor is nonnegative. -/
  sicFactor_nonneg : 0 ≤ C.sicFactor
  /-- Residual SIC factor is at most `1`. -/
  sicFactor_le_one : C.sicFactor ≤ 1

/-- In a physical NOMA configuration, every user's squared channel gain is strictly positive. -/
theorem IsPhysicalNoma.gainSq_pos {N : ℕ} (C : DownlinkNoma N) [IsPhysicalNoma C] (n : Fin N) :
    0 < C.gainSq n :=
  sq_pos_of_pos (norm_pos_iff.mpr (IsPhysicalNoma.channelGain_ne_zero n))

/-- In a physical NOMA configuration, the transmit SNR is strictly positive. -/
theorem IsPhysicalNoma.snr_pos {N : ℕ} (C : DownlinkNoma N) [IsPhysicalNoma C] :
    0 < C.snr :=
  div_pos IsPhysicalNoma.txPower_pos IsPhysicalNoma.noiseVar_pos

/-- In a physical NOMA configuration, every user's power allocation fraction is nonnegative. -/
theorem IsPhysicalNoma.powerAlloc_nonneg {N : ℕ} (C : DownlinkNoma N) [IsPhysicalNoma C]
    (n : Fin N) :
    0 ≤ C.powerAlloc n :=
  (IsPhysicalNoma.powerAlloc_pos n).le

/-- In a physical NOMA configuration, `C.gainSq` is strictly antitone. -/
theorem IsPhysicalNoma.gainSq_strictAnti {N : ℕ} (C : DownlinkNoma N) [IsPhysicalNoma C] :
    StrictAnti C.gainSq :=
  IsPhysicalNoma.channelGain_gainSq_strictAnti

/-- In a physical NOMA configuration, every decoded SINR is strictly positive. -/
theorem IsPhysicalNoma.sinr_pos {N : ℕ} (C : DownlinkNoma N) [IsPhysicalNoma C]
    (D : DecodingOrder N) (n m : Fin N) :
    0 < C.sinr D n m :=
  Papers.arxiv_2103_16478.sinr_pos (IsPhysicalNoma.gainSq_pos C m)
    (IsPhysicalNoma.powerAlloc_nonneg C) (IsPhysicalNoma.powerAlloc_pos n)
    IsPhysicalNoma.sicFactor_nonneg (IsPhysicalNoma.snr_pos C) D

/-- In a physical NOMA configuration, every decoded SINR is nonnegative. -/
theorem IsPhysicalNoma.sinr_nonneg {N : ℕ} (C : DownlinkNoma N) [IsPhysicalNoma C]
    (D : DecodingOrder N) (n m : Fin N) :
    0 ≤ C.sinr D n m :=
  (IsPhysicalNoma.sinr_pos C D n m).le

/-- In a physical NOMA configuration, every decoded data rate is nonnegative. -/
theorem IsPhysicalNoma.dataRate_nonneg {N : ℕ} (C : DownlinkNoma N) [IsPhysicalNoma C]
    (D : DecodingOrder N) (n m : Fin N) :
    0 ≤ C.dataRate D n m :=
  Papers.arxiv_2103_16478.dataRate_nonneg (IsPhysicalNoma.sinr_nonneg C D n m)

/-- Every user's secrecy rate in a `DownlinkNoma` configuration is nonnegative. -/
theorem DownlinkNoma.secrecyRate_nonneg {N : ℕ} (C : DownlinkNoma N) (D : DecodingOrder N)
    (n : Fin N) :
    0 ≤ C.secrecyRate D n :=
  Papers.arxiv_2103_16478.secrecyRate_nonneg _ _ _ _ _ n

/-- Mean channel power gain `λₙ = Lc * dₙ ^ (-e)` from path loss constant `Lc`, path loss
exponent `e`, and user distance `dₙ`. -/
noncomputable def pathLossMean (Lc e d : ℝ) : ℝ := Lc * d ^ (-e)

/-- Definitional unfolding of `pathLossMean`. -/
theorem pathLossMean_def (Lc e d : ℝ) : pathLossMean Lc e d = Lc * d ^ (-e) := rfl

/-- `pathLossMean Lc e d` is strictly positive whenever `0 < Lc` and `0 < d`. -/
theorem pathLossMean_pos {Lc e d : ℝ} (hLc : 0 < Lc) (hd : 0 < d) :
    0 < pathLossMean Lc e d :=
  mul_pos hLc (Real.rpow_pos_of_pos hd (-e))

/-- Joint Rayleigh fading channel gain distribution over `Fin N → ℂ`, modeled as a centered
proper complex Gaussian vector with diagonal covariance given by the path-loss means
`pathLossMean Lc e (d n)`. -/
noncomputable def rayleighChannelLaw {N : ℕ} (Lc e : ℝ) (d : Fin N → ℝ) :
    Measure (Fin N → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0
    (Matrix.diagonal fun n ↦ (pathLossMean Lc e (d n) : ℂ))

/-- Definitional unfolding of `rayleighChannelLaw`. -/
theorem rayleighChannelLaw_def {N : ℕ} (Lc e : ℝ) (d : Fin N → ℝ) :
    rayleighChannelLaw Lc e d =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal fun n ↦ (pathLossMean Lc e (d n) : ℂ)) := rfl

/-- `rayleighChannelLaw` is a probability measure for all parameters. -/
instance instIsProbabilityMeasureRayleighChannelLaw {N : ℕ} (Lc e : ℝ) (d : Fin N → ℝ) :
    IsProbabilityMeasure (rayleighChannelLaw Lc e d) := by
  rw [rayleighChannelLaw_def]
  infer_instance

private lemma rayleighChannelCov_posSemidef {N : ℕ} {Lc e : ℝ} {d : Fin N → ℝ}
    (hLc : 0 < Lc) (hd : ∀ k, 0 < d k) :
    (Matrix.diagonal fun k ↦ (pathLossMean Lc e (d k) : ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro k
  exact Complex.zero_le_real.mpr (pathLossMean_pos hLc (hd k)).le

/-- Under `rayleighChannelLaw`, the squared modulus `‖h n‖ ^ 2` pushes forward to the exponential
distribution with rate `1 / pathLossMean Lc e (d n)` (mean `pathLossMean Lc e (d n)`). -/
theorem map_norm_sq_rayleighChannelLaw {N : ℕ} {Lc e : ℝ} {d : Fin N → ℝ}
    (hLc : 0 < Lc) (hd : ∀ k, 0 < d k) (n : Fin N) :
    (rayleighChannelLaw Lc e d).map (fun h ↦ ‖h n‖ ^ 2) =
      expMeasure (1 / pathLossMean Lc e (d n)) := by
  have hC := rayleighChannelCov_posSemidef (e := e) hLc hd
  have hmean : 0 < pathLossMean Lc e (d n) := pathLossMean_pos hLc (hd n)
  have hmap := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC n
  simp only [Pi.zero_apply, sub_zero, Matrix.diagonal_apply_eq, Complex.ofReal_re] at hmap
  rw [rayleighChannelLaw_def, hmap]
  exact TauCeti.Probability.expMeasure_map_const_mul hmean

/-- Under `rayleighChannelLaw`, each channel power gain `‖h n‖ ^ 2` has the exponential law with
rate `1 / pathLossMean Lc e (d n)`. -/
theorem hasLaw_norm_sq_rayleighChannelLaw {N : ℕ} {Lc e : ℝ} {d : Fin N → ℝ}
    (hLc : 0 < Lc) (hd : ∀ k, 0 < d k) (n : Fin N) :
    HasLaw (fun h : Fin N → ℂ ↦ ‖h n‖ ^ 2) (expMeasure (1 / pathLossMean Lc e (d n)))
      (rayleighChannelLaw Lc e d) :=
  HasLaw.mk (by fun_prop : Measurable (fun h : Fin N → ℂ ↦ ‖h n‖ ^ 2)).aemeasurable
    (map_norm_sq_rayleighChannelLaw hLc hd n)

/-- Under `rayleighChannelLaw`, the expected channel power gain `‖h n‖ ^ 2` equals the path-loss
mean `pathLossMean Lc e (d n)`. -/
theorem integral_norm_sq_rayleighChannelLaw {N : ℕ} {Lc e : ℝ} {d : Fin N → ℝ}
    (hLc : 0 < Lc) (hd : ∀ k, 0 < d k) (n : Fin N) :
    ∫ h, ‖h n‖ ^ 2 ∂(rayleighChannelLaw Lc e d) = pathLossMean Lc e (d n) := by
  have hmean : 0 < pathLossMean Lc e (d n) := pathLossMean_pos hLc (hd n)
  have hmeas : AEMeasurable (fun h : Fin N → ℂ ↦ ‖h n‖ ^ 2) (rayleighChannelLaw Lc e d) :=
    (by fun_prop : Measurable (fun h : Fin N → ℂ ↦ ‖h n‖ ^ 2)).aemeasurable
  have hint := MeasureTheory.integral_map hmeas (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
  rw [map_norm_sq_rayleighChannelLaw hLc hd n,
    TauCeti.Probability.integral_id_expMeasure (one_div_pos.mpr hmean), one_div, inv_inv] at hint
  exact hint.symm

/-- Under `rayleighChannelLaw`, the channel amplitude `‖h n‖` pushes forward to the Rayleigh
distribution `chiMeasure 2 (Real.sqrt (pathLossMean Lc e (d n) / 2))`. -/
theorem map_norm_rayleighChannelLaw {N : ℕ} {Lc e : ℝ} {d : Fin N → ℝ}
    (hLc : 0 < Lc) (hd : ∀ k, 0 < d k) (n : Fin N) :
    (rayleighChannelLaw Lc e d).map (fun h ↦ ‖h n‖) =
      TauCeti.Probability.chiMeasure 2 (Real.sqrt (pathLossMean Lc e (d n) / 2)) := by
  have hC := rayleighChannelCov_posSemidef (e := e) hLc hd
  have hmean : 0 < pathLossMean Lc e (d n) := pathLossMean_pos hLc (hd n)
  have hmap := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure 0 hC n
    (by simp [hmean])
  simpa only [rayleighChannelLaw_def, Pi.zero_apply, sub_zero, Matrix.diagonal_apply_eq,
    Complex.ofReal_re] using hmap

/-- Under `rayleighChannelLaw`, each channel amplitude `‖h n‖` has the Rayleigh law
`chiMeasure 2 (Real.sqrt (pathLossMean Lc e (d n) / 2))`. -/
theorem hasLaw_norm_rayleighChannelLaw {N : ℕ} {Lc e : ℝ} {d : Fin N → ℝ}
    (hLc : 0 < Lc) (hd : ∀ k, 0 < d k) (n : Fin N) :
    HasLaw (fun h : Fin N → ℂ ↦ ‖h n‖)
      (TauCeti.Probability.chiMeasure 2 (Real.sqrt (pathLossMean Lc e (d n) / 2)))
      (rayleighChannelLaw Lc e d) :=
  HasLaw.mk (by fun_prop : Measurable (fun h : Fin N → ℂ ↦ ‖h n‖)).aemeasurable
    (map_norm_rayleighChannelLaw hLc hd n)

end SystemModel

/-! ### Power Allocation Scheme -/

section PowerAllocation

/-- Parametric power allocation coefficient `αₙ = ((g n) ^ β * ∑ p, (g p) ^ (-β))⁻¹` for
user `n` given channel power gains `g` and exponent `β`. -/
noncomputable def paCoeff {N : ℕ} (g : Fin N → ℝ) (β : ℝ) (n : Fin N) : ℝ :=
  1 / ((g n) ^ β * ∑ p : Fin N, 1 / (g p) ^ β)

/-- Definitional unfolding of `paCoeff`. -/
theorem paCoeff_def {N : ℕ} (g : Fin N → ℝ) (β : ℝ) (n : Fin N) :
    paCoeff g β n = 1 / ((g n) ^ β * ∑ p : Fin N, 1 / (g p) ^ β) := rfl

private lemma paCoeff_denom_sum_pos {N : ℕ} {g : Fin N → ℝ} (hg : ∀ k, 0 < g k) (β : ℝ)
    (n : Fin N) :
    0 < ∑ p : Fin N, 1 / (g p) ^ β :=
  Finset.sum_pos (fun p _ ↦ one_div_pos.mpr (Real.rpow_pos_of_pos (hg p) β))
    ⟨n, Finset.mem_univ n⟩

/-- Each power allocation coefficient `paCoeff g β n` is strictly positive whenever all channel
power gains are strictly positive. -/
theorem paCoeff_pos {N : ℕ} {g : Fin N → ℝ} (hg : ∀ k, 0 < g k) (β : ℝ) (n : Fin N) :
    0 < paCoeff g β n := by
  rw [paCoeff_def]
  exact one_div_pos.mpr (mul_pos (Real.rpow_pos_of_pos (hg n) β) (paCoeff_denom_sum_pos hg β n))

/-- The power allocation coefficients `paCoeff g β n` sum to `1` whenever `0 < N` and all
channel power gains are strictly positive. -/
theorem sum_paCoeff_eq_one {N : ℕ} (hN : 0 < N) {g : Fin N → ℝ} (hg : ∀ k, 0 < g k) (β : ℝ) :
    ∑ n : Fin N, paCoeff g β n = 1 := by
  have hsum_pos : 0 < ∑ p : Fin N, 1 / (g p) ^ β := paCoeff_denom_sum_pos hg β ⟨0, hN⟩
  simp_rw [paCoeff_def, ← div_div, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

/-- At `β = 0`, `paCoeff` gives equal power allocation `1 / N` to every user. -/
theorem paCoeff_zero {N : ℕ} (g : Fin N → ℝ) (n : Fin N) :
    paCoeff g 0 n = 1 / (N : ℝ) := by
  simp [paCoeff_def]

/-- When channel power gains are positive and strictly decreasing, `paCoeff g β` is strictly
antitone for `β < 0` (assigning less power to weaker users). -/
theorem paCoeff_strictAnti_of_neg {N : ℕ} {g : Fin N → ℝ} (hg_pos : ∀ k, 0 < g k)
    (hg_anti : StrictAnti g) {β : ℝ} (hβ : β < 0) :
    StrictAnti (paCoeff g β) := by
  intro m n hmn
  have hsum : 0 < ∑ p : Fin N, 1 / (g p) ^ β := paCoeff_denom_sum_pos hg_pos β m
  have hrpow : (g m) ^ β < (g n) ^ β := Real.rpow_lt_rpow_of_neg (hg_pos n) (hg_anti hmn) hβ
  have hden_pos : 0 < (g m) ^ β * ∑ p : Fin N, 1 / (g p) ^ β :=
    mul_pos (Real.rpow_pos_of_pos (hg_pos m) β) hsum
  rw [paCoeff_def, paCoeff_def]
  exact one_div_lt_one_div_of_lt hden_pos (mul_lt_mul_of_pos_right hrpow hsum)

/-- When channel power gains are positive and strictly decreasing, `paCoeff g β` is strictly
monotone for `0 < β` (assigning less power to stronger users). -/
theorem paCoeff_strictMono_of_pos {N : ℕ} {g : Fin N → ℝ} (hg_pos : ∀ k, 0 < g k)
    (hg_anti : StrictAnti g) {β : ℝ} (hβ : 0 < β) :
    StrictMono (paCoeff g β) := by
  intro m n hmn
  have hsum : 0 < ∑ p : Fin N, 1 / (g p) ^ β := paCoeff_denom_sum_pos hg_pos β m
  have hrpow : (g n) ^ β < (g m) ^ β := Real.rpow_lt_rpow (hg_pos n).le (hg_anti hmn) hβ
  have hden_pos : 0 < (g n) ^ β * ∑ p : Fin N, 1 / (g p) ^ β :=
    mul_pos (Real.rpow_pos_of_pos (hg_pos n) β) hsum
  rw [paCoeff_def, paCoeff_def]
  exact one_div_lt_one_div_of_lt hden_pos (mul_lt_mul_of_pos_right hrpow hsum)

/-- Concrete three-user `DownlinkNoma` configuration with strictly decreasing channel power gains
and normalized `paCoeff` power allocation. -/
noncomputable def sampleThreeUserNoma : DownlinkNoma 3 where
  channelGain n := ((3 - n.1 : ℕ) : ℂ)
  powerAlloc := paCoeff (fun n : Fin 3 ↦ ‖((3 - n.1 : ℕ) : ℂ)‖ ^ 2) (1 / 2)
  txPower := 10
  noiseVar := 1
  sicFactor := 1 / 10

private lemma sampleThreeUserNoma_gainSq_pos (k : Fin 3) :
    0 < ‖((3 - k.1 : ℕ) : ℂ)‖ ^ 2 := by
  rw [Complex.norm_natCast]
  exact pow_pos (Nat.cast_pos.mpr (by omega)) 2

/-- Physical validity witness for `sampleThreeUserNoma`. -/
instance instIsPhysicalNomaSampleThreeUserNoma : IsPhysicalNoma sampleThreeUserNoma where
  channelGain_gainSq_strictAnti a b hab := by
    change ‖((3 - b.1 : ℕ) : ℂ)‖ ^ 2 < ‖((3 - a.1 : ℕ) : ℂ)‖ ^ 2
    rw [Complex.norm_natCast, Complex.norm_natCast]
    exact pow_lt_pow_left₀ (Nat.cast_lt.mpr (by omega)) (Nat.cast_nonneg _) (by decide)
  channelGain_ne_zero n := by
    change ((3 - n.1 : ℕ) : ℂ) ≠ 0
    exact Nat.cast_ne_zero.mpr (by omega)
  powerAlloc_pos n := paCoeff_pos sampleThreeUserNoma_gainSq_pos (1 / 2) n
  powerAlloc_sum := sum_paCoeff_eq_one (by decide) sampleThreeUserNoma_gainSq_pos (1 / 2)
  txPower_pos := by norm_num [sampleThreeUserNoma]
  noiseVar_pos := by norm_num [sampleThreeUserNoma]
  sicFactor_nonneg := by norm_num [sampleThreeUserNoma]
  sicFactor_le_one := by norm_num [sampleThreeUserNoma]

end PowerAllocation

end Papers.arxiv_2103_16478
