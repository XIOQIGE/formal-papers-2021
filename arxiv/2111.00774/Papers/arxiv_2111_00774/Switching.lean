module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander M. Romanov, "On the number of
   $q$-ary quasi-perfect codes with covering radius 2", arXiv:2111.00774 (v1),
   https://arxiv.org/abs/2111.00774. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00774.CosetSwitching

/-!
# Section 3 (Part 2B): Single- and Multi-Coset Switching Constructions (Theorems 6 and 7)

This module formalizes Theorems 6 and 7 of Section 3 (*Switching construction*) of
Alexander M. Romanov, *"On the number of $q$-ary quasi-perfect codes with covering radius 2"*
(`arXiv:2111.00774v1`):

1. **Theorem 6 (``) — Single-coset switching**:
   - `singleSwitchedCode F m P_i x lam`:
     $({RM}_q((q - 1)m - 2, m) \setminus (\mathcal{R}_i + \mathbf{x})) \cup
     (\mathcal{R}_i + \mathbf{x} + \lambda \mathbf{e}_{P_i})$.
   - `tripleCoset_ssubset_rmCodimTwo_iff`, `zero_mem_singleSwitchedCode_iff`,
     `isNonlinearCode_singleSwitchedCode`, and
     `not_areEquivalentCodes_of_isLinearCode_singleSwitchedCode`.
   - `theorem_6`: for $q \ge 3$, $m \ge 2$, $\mathbf{x} \in {RM}_q((q - 1)m - 2, m)$, and
     $\lambda \ne 0$, `singleSwitchedCode F m P_i x lam` is a $q$-ary nonlinear quasi-perfect code
     with parameters $(q^m, q^{q^m - m - 1}, 3; 2)_q$.
2. **Theorem 7 (``) — Multi-coset switching**:
   - `multiSwitchedCode F P_i x lam`:
     $\bigcup_{t} (\mathcal{R}_i + \mathbf{x}_t + \lambda_t \mathbf{e}_{P_i})$.
   - `iUnion_tripleCoset_eq_rmCodimTwo`, `zero_mem_multiSwitchedCode_of_eq_zero`, and `theorem_7`:
     for $q \ge 3$, $m \ge 2$, any family of $q^{[m]_q - m}$ pairwise disjoint cosets
     $\mathcal{R}_i + \mathbf{x}_t \subset {RM}_q((q - 1)m - 2, m)$, and any shifts
     $\lambda_t \in F$, `multiSwitchedCode F P_i x lam` is a $q$-ary quasi-perfect code with
     parameters $(q^m, q^{q^m - m - 1}, 3; 2)_q$.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_00774

open Finset Matrix MvPolynomial Submodule TauCeti
open scoped BigOperators

variable (F : Type*) [Field F] [Fintype F]

/-! ### 1. Theorem 6: Single-Coset Switching Construction -/

/-- The single-coset switched code
$$\mathcal{C}' = \big({RM}_q((q - 1)m - 2, m) \setminus (\mathcal{R}_i + \mathbf{x})\big)
  \cup \big(\mathcal{R}_i + \mathbf{x} + \lambda \mathbf{e}_{P_i}\big)$$
of Theorem 6 (``, Section 3, p. 4). -/
def singleSwitchedCode [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (x : (Fin m → F) → F) (lam : F) : Set ((Fin m → F) → F) :=
  ((rmCodimTwo F m : Set ((Fin m → F) → F)) \ tripleCoset F m P_i x) ∪
    shiftedTripleCoset F m P_i x lam

/-- Definitional expansion of `singleSwitchedCode`. -/
theorem singleSwitchedCode_def [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (x : (Fin m → F) → F) (lam : F) :
    singleSwitchedCode F m P_i x lam =
      ((rmCodimTwo F m : Set ((Fin m → F) → F)) \ tripleCoset F m P_i x) ∪
        shiftedTripleCoset F m P_i x lam := by
  rfl

/-- Membership characterization for `singleSwitchedCode`. -/
theorem mem_singleSwitchedCode_iff [DecidableEq F] {m : ℕ} {P_i : Fin m → F}
    {x : (Fin m → F) → F} {lam : F} {y : (Fin m → F) → F} :
    y ∈ singleSwitchedCode F m P_i x lam ↔
      (y ∈ rmCodimTwo F m ∧ y ∉ tripleCoset F m P_i x) ∨
        y ∈ shiftedTripleCoset F m P_i x lam :=
  Iff.rfl

/-- For $q \ge 3$ and $m \ge 2$, the strict inclusion
$\mathcal{R}_i + \mathbf{x} \subset {RM}_q((q - 1)m - 2, m)$ holds if and only if
$\mathbf{x} \in {RM}_q((q - 1)m - 2, m)$ (Section 3, Theorem 6, p. 4). -/
theorem tripleCoset_ssubset_rmCodimTwo_iff [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 2 ≤ m) (P_i : Fin m → F) {x : (Fin m → F) → F} :
    tripleCoset F m P_i x ⊂ (rmCodimTwo F m : Set ((Fin m → F) → F)) ↔
      x ∈ rmCodimTwo F m := by
  constructor
  · intro hss
    exact hss.subset (self_mem_tripleCoset F m P_i x)
  · intro hx
    refine ⟨tripleCoset_subset_rmCodimTwo F P_i hx, ?_⟩
    intro hsub
    obtain ⟨z, hz_rm, hz_not_R⟩ := exists_mem_rmCodimTwo_notMem_tripleSubspace F hq hm P_i
    have hzx_rm : z + x ∈ rmCodimTwo F m := Submodule.add_mem _ hz_rm hx
    have hzx_coset : z + x ∈ tripleCoset F m P_i x := hsub hzx_rm
    rw [mem_tripleCoset_iff, add_sub_cancel_right] at hzx_coset
    exact hz_not_R hzx_coset

/-- The shift map assigning `lam` on `tripleCoset F m P_i x` and `0` elsewhere. -/
def singleSwitchShift [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (x : (Fin m → F) → F) (lam : F) (c : (Fin m → F) → F) : F := by
  classical
  exact if c ∈ tripleCoset F m P_i x then lam else 0

/-- Definitional expansion of `singleSwitchShift`. -/
theorem singleSwitchShift_def [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (x : (Fin m → F) → F) (lam : F) (c : (Fin m → F) → F) :
    singleSwitchShift F m P_i x lam c =
      by classical exact if c ∈ tripleCoset F m P_i x then lam else 0 := by
  rfl

/-- For `x ∈ rmCodimTwo F m`, `singleSwitchedCode F m P_i x lam` is the `cosetSwitchedCode`
associated to `singleSwitchShift F m P_i x lam`. -/
theorem singleSwitchedCode_eq_cosetSwitchedCode [DecidableEq F] {m : ℕ} (P_i : Fin m → F)
    {x : (Fin m → F) → F} (hx : x ∈ rmCodimTwo F m) (lam : F) :
    singleSwitchedCode F m P_i x lam =
      cosetSwitchedCode F m P_i (singleSwitchShift F m P_i x lam) := by
  classical
  ext y
  simp only [singleSwitchedCode_def, cosetSwitchedCode_def, Set.mem_union, Set.mem_sdiff,
    SetLike.mem_coe, Set.mem_image]
  constructor
  · rintro (⟨hy_rm, hy_not⟩ | hy_shift)
    · refine ⟨y, hy_rm, ?_⟩
      rw [singleSwitchShift_def, ite_eq_right hy_not, zero_smul, add_zero]
    · rw [shiftedTripleCoset_eq_image] at hy_shift
      rcases hy_shift with ⟨c, hc_coset, rfl⟩
      refine ⟨c, tripleCoset_subset_rmCodimTwo F P_i hx hc_coset, ?_⟩
      rw [singleSwitchShift_def, ite_eq_left hc_coset]
  · rintro ⟨c, hc_rm, rfl⟩
    by_cases hc_coset : c ∈ tripleCoset F m P_i x
    · right
      rw [shiftedTripleCoset_eq_image]
      refine ⟨c, hc_coset, ?_⟩
      rw [singleSwitchShift_def, ite_eq_left hc_coset]
    · left
      rw [singleSwitchShift_def, ite_eq_right hc_coset, zero_smul, add_zero]
      exact ⟨hc_rm, hc_coset⟩

theorem isCosetInvariantShift_singleSwitch [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (x : (Fin m → F) → F) (lam : F) :
    IsCosetInvariantShift F m P_i (singleSwitchShift F m P_i x lam) := by
  classical
  rw [isCosetInvariantShift_def]
  intro c₁ c₂ _ _ h12
  have hiff : c₁ ∈ tripleCoset F m P_i x ↔ c₂ ∈ tripleCoset F m P_i x := by
    simp only [mem_tripleCoset_iff]
    constructor
    · intro h1
      have : c₂ - x = (c₁ - x) - (c₁ - c₂) := by abel
      rw [this]
      exact Submodule.sub_mem _ h1 h12
    · intro h2
      have : c₁ - x = (c₁ - c₂) + (c₂ - x) := by abel
      rw [this]
      exact Submodule.add_mem _ h12 h2
  rw [singleSwitchShift_def, singleSwitchShift_def]
  by_cases h : c₁ ∈ tripleCoset F m P_i x
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- For any `c ∈ rmCodimTwo F m` and `lam ≠ 0`, `c` belongs to `singleSwitchedCode F m P_i x lam`
if and only if `c ∉ tripleCoset F m P_i x`. -/
theorem mem_singleSwitchedCode_iff_of_mem_rmCodimTwo [DecidableEq F] {m : ℕ}
    {P_i : Fin m → F} {x c : (Fin m → F) → F} (hx : x ∈ rmCodimTwo F m)
    (hc : c ∈ rmCodimTwo F m) {lam : F} (hlam : lam ≠ 0) :
    c ∈ singleSwitchedCode F m P_i x lam ↔ c ∉ tripleCoset F m P_i x := by
  rw [mem_singleSwitchedCode_iff]
  constructor
  · rintro (⟨_, hnot⟩ | hshift)
    · exact hnot
    · exfalso
      have hsub : c - lam • (Pi.single P_i (1 : F) : (Fin m → F) → F) ∈ rmCodimTwo F m := by
        rw [mem_shiftedTripleCoset_iff] at hshift
        exact tripleCoset_subset_rmCodimTwo F P_i hx ((mem_tripleCoset_iff F).mpr hshift)
      have hbasis_rm : lam • (Pi.single P_i (1 : F) : (Fin m → F) → F) ∈ rmCodimTwo F m := by
        simpa using Submodule.sub_mem _ hc hsub
      have hsum0 := ((mem_rmCodimTwo_iff F).mp hbasis_rm).1
      simp [← Finset.mul_sum, hlam] at hsum0
  · intro hnot
    exact Or.inl ⟨hc, hnot⟩

/-- For `x ∈ rmCodimTwo F m` and `lam ≠ 0`, `singleSwitchedCode F m P_i x lam` contains the
all-zero codeword `0` if and only if `x ∉ tripleSubspace F m P_i`. -/
theorem zero_mem_singleSwitchedCode_iff [DecidableEq F] {m : ℕ} {P_i : Fin m → F}
    {x : (Fin m → F) → F} (hx : x ∈ rmCodimTwo F m) {lam : F} (hlam : lam ≠ 0) :
    (0 : (Fin m → F) → F) ∈ singleSwitchedCode F m P_i x lam ↔ x ∉ tripleSubspace F m P_i := by
  rw [mem_singleSwitchedCode_iff_of_mem_rmCodimTwo F hx (Submodule.zero_mem _) hlam,
    mem_tripleCoset_iff, zero_sub, Submodule.neg_mem_iff]

/-- For $q \ge 3$, $m \ge 2$, `x ∈ rmCodimTwo F m`, and `lam ≠ 0`,
`singleSwitchedCode F m P_i x lam` is not closed under the affine operation
`(a, b, c) ↦ a - b + c`, and therefore is not equivalent under `AreEquivalentCodes F` to any linear
code `L`. -/
theorem not_areEquivalentCodes_of_isLinearCode_singleSwitchedCode [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 2 ≤ m) (P_i : Fin m → F)
    {x : (Fin m → F) → F} (hx : x ∈ rmCodimTwo F m) {lam : F} (hlam : lam ≠ 0)
    {C : Set ((Fin m → F) → F)} (hlin : IsLinearCode F C) :
    ¬AreEquivalentCodes F C (singleSwitchedCode F m P_i x lam) := by
  rw [isLinearCode_def] at hlin
  rcases hlin with ⟨L, rfl⟩
  rw [areEquivalentCodes_def]
  rintro ⟨v, M, hEq⟩
  have haffine : ∀ a ∈ singleSwitchedCode F m P_i x lam,
      ∀ b ∈ singleSwitchedCode F m P_i x lam,
      ∀ c ∈ singleSwitchedCode F m P_i x lam,
      a - b + c ∈ singleSwitchedCode F m P_i x lam := by
    rw [hEq]
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ _ ⟨x₃, hx₃, rfl⟩
    refine ⟨x₁ - x₂ + x₃, Submodule.add_mem _ (Submodule.sub_mem _ hx₁ hx₂) hx₃, ?_⟩
    dsimp only
    rw [map_add, map_sub]
    abel
  obtain ⟨z, hz_rm, hz_not_R⟩ := exists_mem_rmCodimTwo_notMem_tripleSubspace F hq hm P_i
  obtain ⟨μ, hμ0, hμ1⟩ := exists_ne_zero_ne_one_of_three_le_card F hq
  let a := x + z
  let b := x + μ • z
  let c := x + (μ - 1) • z
  have ha : a ∈ singleSwitchedCode F m P_i x lam := by
    rw [mem_singleSwitchedCode_iff_of_mem_rmCodimTwo F hx (Submodule.add_mem _ hx hz_rm) hlam]
    simpa [a] using hz_not_R
  have hb : b ∈ singleSwitchedCode F m P_i x lam := by
    rw [mem_singleSwitchedCode_iff_of_mem_rmCodimTwo F hx
      (Submodule.add_mem _ hx (Submodule.smul_mem _ μ hz_rm)) hlam]
    rw [mem_tripleCoset_iff]
    intro hmem
    apply hz_not_R
    have hμz : μ • z ∈ tripleSubspace F m P_i := by simpa [b] using hmem
    simpa [smul_smul, inv_mul_cancel₀ hμ0] using Submodule.smul_mem _ μ⁻¹ hμz
  have hc : c ∈ singleSwitchedCode F m P_i x lam := by
    rw [mem_singleSwitchedCode_iff_of_mem_rmCodimTwo F hx
      (Submodule.add_mem _ hx (Submodule.smul_mem _ (μ - 1) hz_rm)) hlam]
    rw [mem_tripleCoset_iff]
    intro hmem
    apply hz_not_R
    have hμ1z : (μ - 1) • z ∈ tripleSubspace F m P_i := by simpa [c] using hmem
    have hμ1_ne : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
    simpa [smul_smul, inv_mul_cancel₀ hμ1_ne] using Submodule.smul_mem _ (μ - 1)⁻¹ hμ1z
  have habc : a - b + c = x := by
    dsimp [a, b, c]
    rw [sub_smul, one_smul]
    abel
  have hx_in : x ∈ singleSwitchedCode F m P_i x lam := habc ▸ haffine a ha b hb c hc
  have hx_not : x ∉ tripleCoset F m P_i x :=
    (mem_singleSwitchedCode_iff_of_mem_rmCodimTwo F hx hx hlam).mp hx_in
  exact hx_not (self_mem_tripleCoset F m P_i x)

/-- For $q \ge 3$, $m \ge 2$, `x ∈ rmCodimTwo F m`, and `lam ≠ 0`,
`singleSwitchedCode F m P_i x lam` is a nonlinear code. -/
theorem isNonlinearCode_singleSwitchedCode [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 2 ≤ m) (P_i : Fin m → F)
    {x : (Fin m → F) → F} (hx : x ∈ rmCodimTwo F m) {lam : F} (hlam : lam ≠ 0) :
    IsNonlinearCode F (singleSwitchedCode F m P_i x lam) := by
  rw [isNonlinearCode_def]
  intro hlin
  exact not_areEquivalentCodes_of_isLinearCode_singleSwitchedCode F hq hm P_i hx hlam hlin
    (areEquivalentCodes_refl F _)

/-- **Theorem 6** (``): let $q \ge 3$, $m \ge 2$, and $n = q^m$. Let
$\mathcal{R}_i + \mathbf{x} \subset {RM}_q((q - 1)m - 2, m)$. Then
$$\mathcal{C}' = \big({RM}_q((q - 1)m - 2, m) \setminus (\mathcal{R}_i + \mathbf{x})\big)
  \cup \big(\mathcal{R}_i + \mathbf{x} + \lambda \mathbf{e}_{P_i}\big)$$
is a $q$-ary nonlinear quasi-perfect code with parameters $(n, q^{n - m - 1}, 3; 2)_q$ for any
$\lambda \in F \setminus \{0\}$ and any $P_i \in F^m$. -/
theorem theorem_6 [DecidableEq F] {m : ℕ} (hq : 3 ≤ Fintype.card F) (hm : 2 ≤ m)
    (P_i : Fin m → F) {x : (Fin m → F) → F} (hx : x ∈ rmCodimTwo F m)
    {lam : F} (hlam : lam ≠ 0) :
    IsNonlinearCode F (singleSwitchedCode F m P_i x lam) ∧
      IsQuasiPerfectCode (singleSwitchedCode F m P_i x lam) ∧
      HasCodeParameters F (singleSwitchedCode F m P_i x lam)
        (Fintype.card F ^ m) (Fintype.card F ^ (Fintype.card F ^ m - m - 1)) 3 2 := by
  refine ⟨isNonlinearCode_singleSwitchedCode F hq hm P_i hx hlam, ?_⟩
  rw [singleSwitchedCode_eq_cosetSwitchedCode F P_i hx lam]
  exact isQuasiPerfectCode_cosetSwitchedCode F hq (by omega)
    (isCosetInvariantShift_singleSwitch F m P_i x lam)

/-! ### 2. Theorem 7: Multi-Coset Switching Construction -/

/-- The multi-coset switched code
$$\mathcal{C}' =
  \bigcup_{t \in \kappa} (\mathcal{R}_i + \mathbf{x}_t + \lambda_t \mathbf{e}_{P_i})$$
of Theorem 7 (``, Section 3, p. 5). -/
def multiSwitchedCode [DecidableEq F] {m : ℕ} {κ : Type*} (P_i : Fin m → F)
    (x : κ → (Fin m → F) → F) (lam : κ → F) : Set ((Fin m → F) → F) :=
  ⋃ t : κ, shiftedTripleCoset F m P_i (x t) (lam t)

/-- Definitional expansion of `multiSwitchedCode`. -/
theorem multiSwitchedCode_def [DecidableEq F] {m : ℕ} {κ : Type*} (P_i : Fin m → F)
    (x : κ → (Fin m → F) → F) (lam : κ → F) :
    multiSwitchedCode F P_i x lam = ⋃ t : κ, shiftedTripleCoset F m P_i (x t) (lam t) := by
  rfl

/-- Membership characterization for `multiSwitchedCode`. -/
theorem mem_multiSwitchedCode_iff [DecidableEq F] {m : ℕ} {κ : Type*} {P_i : Fin m → F}
    {x : κ → (Fin m → F) → F} {lam : κ → F} {y : (Fin m → F) → F} :
    y ∈ multiSwitchedCode F P_i x lam ↔
      ∃ t : κ, y ∈ shiftedTripleCoset F m P_i (x t) (lam t) := by
  rw [multiSwitchedCode_def, Set.mem_iUnion]

/-- If `0 ∈ tripleCoset F m P_i (x t₀)` and `lam t₀ = 0`, then
`0 ∈ multiSwitchedCode F P_i x lam`. -/
theorem zero_mem_multiSwitchedCode_of_eq_zero [DecidableEq F] {m : ℕ} {κ : Type*}
    {P_i : Fin m → F} {x : κ → (Fin m → F) → F} {lam : κ → F} {t₀ : κ}
    (ht₀ : (0 : (Fin m → F) → F) ∈ tripleCoset F m P_i (x t₀)) (hlam : lam t₀ = 0) :
    (0 : (Fin m → F) → F) ∈ multiSwitchedCode F P_i x lam := by
  rw [mem_multiSwitchedCode_iff]
  refine ⟨t₀, ?_⟩
  rw [mem_shiftedTripleCoset_iff, hlam, zero_smul, sub_zero]
  exact (mem_tripleCoset_iff F).mp ht₀

/-- Any family of $q^{[m]_q - m}$ pairwise disjoint cosets $\mathcal{R}_i + \mathbf{x}_t \subseteq
{RM}_q((q - 1)m - 2, m)$ forms a partition of ${RM}_q((q - 1)m - 2, m)$
(Section 3, proof of Theorem 7, p. 5). -/
theorem iUnion_tripleCoset_eq_rmCodimTwo [DecidableEq F] {m : ℕ} {κ : Type*} [Fintype κ]
    (hq : 3 ≤ Fintype.card F) (hm : 2 ≤ m) (P_i : Fin m → F) (x : κ → (Fin m → F) → F)
    (hcard_κ : Fintype.card κ = Fintype.card F ^ (QAnalogue.qInt (Fintype.card F) m - m))
    (hx : ∀ t : κ, x t ∈ rmCodimTwo F m)
    (hdisj : Pairwise fun t₁ t₂ ↦
      Disjoint (tripleCoset F m P_i (x t₁)) (tripleCoset F m P_i (x t₂))) :
    (⋃ t : κ, tripleCoset F m P_i (x t)) = (rmCodimTwo F m : Set ((Fin m → F) → F)) := by
  classical
  have hsub : (⋃ t : κ, tripleCoset F m P_i (x t)) ⊆ (rmCodimTwo F m : Set ((Fin m → F) → F)) :=
    Set.iUnion_subset fun t ↦ tripleCoset_subset_rmCodimTwo F P_i (hx t)
  refine Set.eq_of_subset_of_ncard_le hsub ?_
  have hncard_union : (⋃ t : κ, tripleCoset F m P_i (x t)).ncard =
      ∑ t : κ, (tripleCoset F m P_i (x t)).ncard := by
    have hbiUnion : (⋃ t : κ, tripleCoset F m P_i (x t)) =
        ((Finset.univ : Finset κ).biUnion
          (fun t ↦ (tripleCoset F m P_i (x t)).toFinset) : Set ((Fin m → F) → F)) := by
      ext y; simp
    rw [hbiUnion, Set.ncard_coe_finset, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun t _ ↦ by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]; rw [Set.disjoint_toFinset]; exact hdisj hne
  rw [hncard_union]
  simp only [ncard_tripleCoset, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_κ,
    ← pow_add, ncard_rmCodimTwo]
  have hlt : m < QAnalogue.qInt (Fintype.card F) m := lt_qInt_of_two_le (by omega) hm
  have h1 := qInt_nat_mul_sub_one (by omega : 1 ≤ Fintype.card F) m
  have h2 : QAnalogue.qInt (Fintype.card F) m ≤
      QAnalogue.qInt (Fintype.card F) m * (Fintype.card F - 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hexp : QAnalogue.qInt (Fintype.card F) m - m +
      (Fintype.card F ^ m - QAnalogue.qInt (Fintype.card F) m - 1) =
      Fintype.card F ^ m - m - 1 := by omega
  rw [hexp]

/-- Under the hypotheses of Theorem 7, every `c ∈ rmCodimTwo F m` belongs to
`tripleCoset F m P_i (x t)` for a unique index `t : κ`, and `multiSwitchedCode F P_i x lam`
coincides with `cosetSwitchedCode F m P_i Λ` for the induced coset-invariant shift `Λ`. -/
theorem multiSwitchedCode_eq_cosetSwitchedCode [DecidableEq F] {m : ℕ} {κ : Type*} [Fintype κ]
    (hq : 3 ≤ Fintype.card F) (hm : 2 ≤ m) (P_i : Fin m → F) (x : κ → (Fin m → F) → F)
    (hcard_κ : Fintype.card κ = Fintype.card F ^ (QAnalogue.qInt (Fintype.card F) m - m))
    (hx : ∀ t : κ, x t ∈ rmCodimTwo F m)
    (hdisj : Pairwise fun t₁ t₂ ↦
      Disjoint (tripleCoset F m P_i (x t₁)) (tripleCoset F m P_i (x t₂))) (lam : κ → F) :
    ∃ Λ : ((Fin m → F) → F) → F,
      IsCosetInvariantShift F m P_i Λ ∧
        (∀ (t : κ) {c : (Fin m → F) → F}, c ∈ tripleCoset F m P_i (x t) → Λ c = lam t) ∧
        multiSwitchedCode F P_i x lam = cosetSwitchedCode F m P_i Λ := by
  classical
  have hunion := iUnion_tripleCoset_eq_rmCodimTwo F hq hm P_i x hcard_κ hx hdisj
  let Λ : ((Fin m → F) → F) → F := fun c ↦
    if h : ∃ t : κ, c ∈ tripleCoset F m P_i (x t) then lam (Classical.choose h) else 0
  have hΛ_apply : ∀ (t : κ) {c : (Fin m → F) → F},
      c ∈ tripleCoset F m P_i (x t) → Λ c = lam t := by
    intro t c hc
    have hex : ∃ t' : κ, c ∈ tripleCoset F m P_i (x t') := ⟨t, hc⟩
    have heq_t : Classical.choose hex = t := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) hc
    dsimp only [Λ]; rw [dite_eq_left hex, heq_t]
  have hΛ_inv : IsCosetInvariantShift F m P_i Λ := by
    rw [isCosetInvariantShift_def]
    intro c₁ c₂ hc₁ _ h12
    have hc₁_union : c₁ ∈ ⋃ t : κ, tripleCoset F m P_i (x t) := hunion.symm ▸ hc₁
    rcases Set.mem_iUnion.mp hc₁_union with ⟨t, hc₁_t⟩
    have hc₂_t : c₂ ∈ tripleCoset F m P_i (x t) := by
      rw [mem_tripleCoset_iff] at hc₁_t ⊢
      have : c₂ - x t = (c₁ - x t) - (c₁ - c₂) := by abel
      rw [this]; exact Submodule.sub_mem _ hc₁_t h12
    rw [hΛ_apply t hc₁_t, hΛ_apply t hc₂_t]
  refine ⟨Λ, hΛ_inv, hΛ_apply, ?_⟩
  ext y
  simp only [multiSwitchedCode_def, cosetSwitchedCode_def, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨t, hy_shift⟩
    rw [shiftedTripleCoset_eq_image] at hy_shift
    rcases hy_shift with ⟨c, hc_t, rfl⟩
    exact ⟨c, tripleCoset_subset_rmCodimTwo F P_i (hx t) hc_t, by rw [hΛ_apply t hc_t]⟩
  · rintro ⟨c, hc_rm, rfl⟩
    rcases Set.mem_iUnion.mp (hunion.symm ▸ hc_rm) with ⟨t, hc_t⟩
    refine ⟨t, ?_⟩
    rw [shiftedTripleCoset_eq_image]
    exact ⟨c, hc_t, by rw [hΛ_apply t hc_t]⟩

/-- **Theorem 7** (``): let $q \ge 3$, $m \ge 2$, and $n = q^m$. Let
$\mathcal{R}_i + \mathbf{x}_t \subset {RM}_q((q - 1)m - 2, m)$ ($t \in \kappa$,
$|\kappa| = q^{[m]_q - m}$) be pairwise disjoint cosets. Then for any $\lambda : \kappa \to F$ and
any $P_i \in F^m$,
$$\mathcal{C}' =
  \bigcup_{t \in \kappa} (\mathcal{R}_i + \mathbf{x}_t + \lambda_t \mathbf{e}_{P_i})$$
is a $q$-ary quasi-perfect code with parameters $(n, q^{n - m - 1}, 3; 2)_q$. -/
theorem theorem_7 [DecidableEq F] {m : ℕ} {κ : Type*} [Fintype κ]
    (hq : 3 ≤ Fintype.card F) (hm : 2 ≤ m) (P_i : Fin m → F)
    (x : κ → (Fin m → F) → F)
    (hcard_κ : Fintype.card κ = Fintype.card F ^ (QAnalogue.qInt (Fintype.card F) m - m))
    (hx : ∀ t : κ, x t ∈ rmCodimTwo F m)
    (hdisj : Pairwise fun t₁ t₂ ↦
      Disjoint (tripleCoset F m P_i (x t₁)) (tripleCoset F m P_i (x t₂)))
    (lam : κ → F) :
    IsQuasiPerfectCode (multiSwitchedCode F P_i x lam) ∧
      HasCodeParameters F (multiSwitchedCode F P_i x lam)
        (Fintype.card F ^ m) (Fintype.card F ^ (Fintype.card F ^ m - m - 1)) 3 2 := by
  obtain ⟨Λ, hΛ_inv, _, hEq⟩ :=
    multiSwitchedCode_eq_cosetSwitchedCode F hq hm P_i x hcard_κ hx hdisj lam
  rw [hEq]
  exact isQuasiPerfectCode_cosetSwitchedCode F hq (by omega) hΛ_inv

end Papers.arxiv_2111_00774

end
