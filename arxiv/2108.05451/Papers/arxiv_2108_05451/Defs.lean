module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Desmond J. Higham, Henry-Louis de
   Kergorlay, "Mean Field Analysis of Hypergraph Contagion Models", arXiv:2108.05451,
   https://arxiv.org/abs/2108.05451. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.ODE.CooperativeComparison
public import PaperLib.Combinatorics.Hypergraph.Defs

import Mathlib.Analysis.Convex.Slope

/-!
# Core Definitions and Structural Properties for Hypergraph Contagion Models

Canonical carrier definitions and shared API for the hypergraph SIS contagion model of Higham and
de Kergorlay (`arXiv:2108.05451`, Sections 2--6 and 8):

- Incidence matrix `incidenceMatrix`, total co-membership matrix `coMembershipMatrix` ($W$), and
  partitioned sub-hyperedge co-membership matrices `familyCoMembershipMatrix` ($W^{(s)}$) on
  `Hypergraph V` (`Mathlib.Combinatorics.Hypergraph.Basic`).
- Independent-Bernoulli subset probability `psi` ($\Psi(h, l)$), stochastic infection rate
  `infectionRate` ($\lambda_i(x)$), first-order mean field vector field `mfField` ($g$), linear
  upper-bound vector field `upperField` ($\tilde g$), expectation-inside alternative mean field
  `altField` ($\hat g$), and multi-type partitioned mean field `multiMfField`.
- Peak per-capita infection constant `cfRate` ($c_f$), collective contagion indicator
  `collectiveRate` ($c_2 \mathbf{1}(x \ge c_1)$), discrete concavity slopes (`f l ≤ f 1 * l` and
  `f (m + 1) - f m ≤ f 1` for concave `f` with `f 0 = 0`), symmetry/nonnegativity of $W$,
  inward-pointing boundary properties and Lipschitz bounds on the unit hypercube
  `ODE.boxCube V 0 1`, and global forward well-posedness on `[0, ∞)` inside `[0, 1]^V`.

All declarations live strictly in `namespace Papers.arxiv_2108_05451`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped BigOperators Hypergraph Matrix NNReal

namespace Papers.arxiv_2108_05451

section IncidenceAndCoMembership

section IncidenceEntry

variable {V : Type*}

/-- Incidence indicator `I_{i, h} ∈ {0, 1}` recording whether vertex `i` belongs to `h`. -/
def incidenceEntry [DecidableEq V] (i : V) (h : Finset V) : ℝ :=
  if i ∈ h then 1 else 0

theorem incidenceEntry_def [DecidableEq V] (i : V) (h : Finset V) :
    incidenceEntry i h = if i ∈ h then 1 else 0 := rfl

@[simp]
theorem incidenceEntry_of_mem [DecidableEq V] {i : V} {h : Finset V} (hi : i ∈ h) :
    incidenceEntry i h = 1 := by
  simp only [incidenceEntry_def, ite_eq_left_iff]
  intro hni; exact (hni hi).elim

@[simp]
theorem incidenceEntry_of_notMem [DecidableEq V] {i : V} {h : Finset V} (hi : i ∉ h) :
    incidenceEntry i h = 0 := by
  simp only [incidenceEntry_def, ite_eq_right_iff]
  intro hm; exact (hi hm).elim

theorem incidenceEntry_nonneg [DecidableEq V] (i : V) (h : Finset V) :
    0 ≤ incidenceEntry i h := by
  by_cases hi : i ∈ h <;> simp [hi]

theorem incidenceEntry_le_one [DecidableEq V] (i : V) (h : Finset V) :
    incidenceEntry i h ≤ 1 := by
  by_cases hi : i ∈ h <;> simp [hi]

end IncidenceEntry

section ActiveEdges

variable {V : Type*} [Fintype V]

/-- Active hyperedges of size `2 ≤ |h|` for a finite hypergraph `H` on vertex type `V`
(converting each hyperedge `e ∈ E(H)` into a canonical `Finset V`). -/
def activeEdges (H : Hypergraph V) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun h ↦ (h : Set V) ∈ E(H) ∧ 2 ≤ h.card)
    (Classical.decPred _) Finset.univ

@[simp]
theorem mem_activeEdges_iff {H : Hypergraph V} {h : Finset V} :
    h ∈ activeEdges H ↔ (h : Set V) ∈ E(H) ∧ 2 ≤ h.card := by
  classical
  simp [activeEdges]

/-- Size-`k` hyperedge slice `C_k = {h ∈ activeEdges H | h.card = k}`. -/
def sizeSlice (H : Hypergraph V) (k : ℕ) : Finset (Finset V) :=
  (activeEdges H).filter fun h ↦ h.card = k

@[simp]
theorem mem_sizeSlice_iff {H : Hypergraph V} {k : ℕ} {h : Finset V} :
    h ∈ sizeSlice H k ↔ h ∈ activeEdges H ∧ h.card = k := by
  simp [sizeSlice]

end ActiveEdges

section Matrices

variable {V : Type*}

/-- Incidence matrix `ℐ ∈ ℝ^{V × activeEdges H}` with entries `1` when `i ∈ h` and `0` otherwise.
-/
def incidenceMatrix [Fintype V] [DecidableEq V] (H : Hypergraph V) : Matrix V (activeEdges H) ℝ :=
  Matrix.of fun i h ↦ incidenceEntry i h.1

@[simp]
theorem incidenceMatrix_apply [Fintype V] [DecidableEq V] (H : Hypergraph V) (i : V)
    (h : activeEdges H) :
    incidenceMatrix H i h = incidenceEntry i h.1 := rfl

/-- Total co-membership matrix `W = ℐ ℐᵀ` whose `(i, j)` entry counts the number of active
hyperedges containing both `i` and `j`. -/
def coMembershipMatrix [Fintype V] [DecidableEq V] (H : Hypergraph V) : Matrix V V ℝ :=
  incidenceMatrix H * (incidenceMatrix H)ᵀ

theorem coMembershipMatrix_def [Fintype V] [DecidableEq V] (H : Hypergraph V) :
    coMembershipMatrix H = incidenceMatrix H * (incidenceMatrix H)ᵀ := rfl

@[simp]
theorem coMembershipMatrix_apply [Fintype V] [DecidableEq V] (H : Hypergraph V) (i j : V) :
    coMembershipMatrix H i j =
      ∑ h ∈ activeEdges H, incidenceEntry i h * incidenceEntry j h := by
  rw [coMembershipMatrix_def, Matrix.mul_apply]
  change ∑ h : activeEdges H, incidenceMatrix H i h * (incidenceMatrix H)ᵀ h j = _
  simp only [Matrix.transpose_apply, incidenceMatrix_apply]
  rw [Finset.sum_subtype (activeEdges H) (fun _ ↦ Iff.rfl)]

theorem coMembershipMatrix_isSymm [Fintype V] [DecidableEq V] (H : Hypergraph V) :
    (coMembershipMatrix H).IsSymm := by
  ext i j; simp [coMembershipMatrix_apply, mul_comm]

theorem coMembershipMatrix_isHermitian [Fintype V] [DecidableEq V] (H : Hypergraph V) :
    (coMembershipMatrix H).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (coMembershipMatrix_isSymm H)

theorem coMembershipMatrix_posSemidef [Fintype V] [DecidableEq V] (H : Hypergraph V) :
    (coMembershipMatrix H).PosSemidef := by
  simpa only [coMembershipMatrix_def, Matrix.transpose_transpose] using
    Matrix.posSemidef_transpose_mul_self (M := (incidenceMatrix H)ᵀ)

theorem coMembershipMatrix_nonneg [Fintype V] [DecidableEq V] (H : Hypergraph V) (i j : V) :
    0 ≤ coMembershipMatrix H i j := by
  rw [coMembershipMatrix_apply]
  refine Finset.sum_nonneg fun h _ ↦ ?_
  exact mul_nonneg (incidenceEntry_nonneg _ _) (incidenceEntry_nonneg _ _)

theorem maxEigenvalue_coMembershipMatrix_nonneg [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Hypergraph V) :
    0 ≤ (coMembershipMatrix_isHermitian H).maxEigenvalue := by
  have h0 := (coMembershipMatrix_posSemidef H).isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp
    (coMembershipMatrix_posSemidef H)
  exact h0.trans (coMembershipMatrix_isHermitian H).minEigenvalue_le_maxEigenvalue

/-- Incidence matrix `ℐ^{(F)}` for a restricted subset `F ⊆ activeEdges H` of hyperedges. -/
def familyIncidenceMatrix [DecidableEq V] (F : Finset (Finset V)) : Matrix V F ℝ :=
  Matrix.of fun i h ↦ incidenceEntry i h.1

@[simp]
theorem familyIncidenceMatrix_apply [DecidableEq V] (F : Finset (Finset V)) (i : V) (h : F) :
    familyIncidenceMatrix F i h = incidenceEntry i h.1 := rfl

/-- Family co-membership matrix `W^{(s)} = ℐ^{(s)} (ℐ^{(s)})ᵀ` for a hyperedge family `F`. -/
def familyCoMembershipMatrix [DecidableEq V] (F : Finset (Finset V)) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ ∑ h ∈ F, incidenceEntry i h * incidenceEntry j h

@[simp]
theorem familyCoMembershipMatrix_apply [DecidableEq V] (F : Finset (Finset V)) (i j : V) :
    familyCoMembershipMatrix F i j = ∑ h ∈ F, incidenceEntry i h * incidenceEntry j h := rfl

theorem familyCoMembershipMatrix_isSymm [DecidableEq V] (F : Finset (Finset V)) :
    (familyCoMembershipMatrix F).IsSymm := by
  ext i j; simp [familyCoMembershipMatrix_apply, mul_comm]

theorem familyCoMembershipMatrix_isHermitian [DecidableEq V] (F : Finset (Finset V)) :
    (familyCoMembershipMatrix F).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (familyCoMembershipMatrix_isSymm F)

theorem familyCoMembershipMatrix_nonneg [DecidableEq V] (F : Finset (Finset V)) (i j : V) :
    0 ≤ familyCoMembershipMatrix F i j := by
  rw [familyCoMembershipMatrix_apply]
  refine Finset.sum_nonneg fun h _ ↦ ?_
  exact mul_nonneg (incidenceEntry_nonneg _ _) (incidenceEntry_nonneg _ _)

theorem familyCoMembershipMatrix_posSemidef [Finite V] [DecidableEq V] (F : Finset (Finset V)) :
    (familyCoMembershipMatrix F).PosSemidef := by
  have := Fintype.ofFinite V
  let M : Matrix F V ℝ := Matrix.of fun h i ↦ incidenceEntry i h.1
  have hEq : familyCoMembershipMatrix F = Mᵀ * M := by
    ext i j
    rw [familyCoMembershipMatrix_apply, Matrix.mul_apply]
    change ∑ h ∈ F, incidenceEntry i h * incidenceEntry j h = ∑ h : F, Mᵀ i h * M h j
    simp only [M, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_subtype F (fun _ ↦ Iff.rfl)
      (fun h ↦ incidenceEntry i h * incidenceEntry j h)
  rw [hEq]
  exact Matrix.posSemidef_transpose_mul_self M

theorem sum_familyCoMembershipMatrix_eq {ι : Type*} [Fintype V] [DecidableEq V]
    {S : Finset ι} {F : ι → Finset (Finset V)} {H : Hypergraph V}
    (hDisj : Pairwise fun s t ↦ s ∈ S → t ∈ S → Disjoint (F s) (F t))
    (hCover : S.biUnion F = activeEdges H) :
    ∑ s ∈ S, familyCoMembershipMatrix (F s) = coMembershipMatrix H := by
  ext i j
  rw [Matrix.sum_apply, coMembershipMatrix_apply, ← hCover]
  simp_rw [familyCoMembershipMatrix_apply]
  exact (Finset.sum_biUnion fun s hs t ht hst ↦ hDisj hst hs ht).symm

end Matrices

end IncidenceAndCoMembership

section BernoulliAndRates

section PsiPoly

variable {V : Type*}

/-- Exact independent-Bernoulli probability polynomial `Ψ(h, l)(p)` from Equation (3.3) of
`arXiv:2108.05451` (`\label{eq:indep}`): sum over all `l`-element subsets `J ⊆ h` of
`(∏ j ∈ J, p j) * (∏ j ∈ h \ J, (1 - p j))`. -/
def psi [DecidableEq V] (h : Finset V) (l : ℕ) (p : V → ℝ) : ℝ :=
  ∑ J ∈ h.powersetCard l, (∏ j ∈ J, p j) * ∏ j ∈ h \ J, (1 - p j)

theorem psi_def [DecidableEq V] (h : Finset V) (l : ℕ) (p : V → ℝ) :
    psi h l p = ∑ J ∈ h.powersetCard l, (∏ j ∈ J, p j) * ∏ j ∈ h \ J, (1 - p j) := rfl

@[simp]
theorem psi_eq_zero_of_lt [DecidableEq V] {h : Finset V} {l : ℕ} (hl : h.card < l) (p : V → ℝ) :
    psi h l p = 0 := by
  simp [psi_def, Finset.powersetCard_eq_empty.mpr hl]

@[simp]
theorem psi_zero [DecidableEq V] (h : Finset V) (p : V → ℝ) :
    psi h 0 p = ∏ j ∈ h, (1 - p j) := by
  simp [psi_def]

@[simp]
theorem psi_zero_vec [DecidableEq V] (h : Finset V) (l : ℕ) :
    psi h l (fun _ ↦ 0) = if l = 0 then 1 else 0 := by
  by_cases hl : l = 0
  · subst hl; simp
  · rw [psi_def, ite_eq_right_iff.mpr fun h0 ↦ (hl h0).elim]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    rw [Finset.mem_powersetCard] at hJ
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (hJ.2 ▸ Nat.pos_of_ne_zero hl)
    rw [Finset.prod_eq_zero hj rfl, zero_mul]

theorem psi_nonneg [DecidableEq V] {h : Finset V} (l : ℕ) {p : V → ℝ}
    (hp : ∀ j ∈ h, 0 ≤ p j ∧ p j ≤ 1) : 0 ≤ psi h l p := by
  rw [psi_def]
  refine Finset.sum_nonneg fun J hJ ↦ mul_nonneg ?_ ?_
  · rw [Finset.mem_powersetCard] at hJ
    exact Finset.prod_nonneg fun j hj ↦ (hp j (hJ.1 hj)).1
  · exact Finset.prod_nonneg fun j hj ↦
      sub_nonneg.mpr (hp j (Finset.mem_sdiff.mp hj).1).2

/-- On `[0, 1]^V`, `∑ l ∈ Finset.range (h.card + 1), psi h l p = 1` (partition of unity). -/
theorem sum_psi_eq_one [DecidableEq V] (h : Finset V) (p : V → ℝ) :
    ∑ l ∈ Finset.range (h.card + 1), psi h l p = 1 := by
  simp_rw [psi_def]
  rw [← Finset.sum_biUnion (fun a _ b _ hab ↦
    Finset.disjoint_left.mpr fun J ha hb ↦ hab <|
      (Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)]
  have hpow : (Finset.range (h.card + 1)).biUnion h.powersetCard = h.powerset := by
    ext J; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.mem_powerset]
    exact ⟨fun ⟨_, _, hJ, _⟩ ↦ hJ, fun hJ ↦ ⟨J.card, Nat.lt_succ_of_le (Finset.card_le_card hJ),
      hJ, rfl⟩⟩
  rw [hpow]
  have hprod : ∏ j ∈ h, (p j + (1 - p j)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ add_sub_cancel _ _
  have hexp := Finset.prod_add (s := h) (f := p) (g := fun j ↦ 1 - p j)
  rw [hprod] at hexp
  exact hexp.symm

theorem psi_le_one [DecidableEq V] {h : Finset V} {l : ℕ} {p : V → ℝ}
    (hp : ∀ j ∈ h, 0 ≤ p j ∧ p j ≤ 1) : psi h l p ≤ 1 := by
  by_cases hl : l ≤ h.card
  · calc psi h l p ≤ ∑ m ∈ Finset.range (h.card + 1), psi h m p :=
        Finset.single_le_sum (fun m _ ↦ psi_nonneg m hp)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
      _ = 1 := sum_psi_eq_one h p
  · rw [psi_eq_zero_of_lt (Nat.lt_of_not_ge hl)]; exact zero_le_one

theorem sum_mul_psi_eq_sum [DecidableEq V] {h : Finset V} (p : V → ℝ) :
    ∑ l ∈ Finset.range (h.card + 1), (l : ℝ) * psi h l p = ∑ j ∈ h, p j := by
  simp_rw [psi_def, Finset.mul_sum]
  have hre : ∀ l ∈ Finset.range (h.card + 1), ∀ J ∈ h.powersetCard l,
      (l : ℝ) * ((∏ i ∈ J, p i) * ∏ i ∈ h \ J, (1 - p i)) =
        ∑ _j ∈ J, ((∏ i ∈ J, p i) * ∏ i ∈ h \ J, (1 - p i)) := by
    intro l _ J hJ
    rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hJ).2]
  calc ∑ l ∈ Finset.range (h.card + 1),
        ∑ J ∈ h.powersetCard l, (l : ℝ) * ((∏ i ∈ J, p i) * ∏ i ∈ h \ J, (1 - p i))
      = ∑ l ∈ Finset.range (h.card + 1),
          ∑ J ∈ h.powersetCard l, ∑ _j ∈ J, ((∏ i ∈ J, p i) * ∏ i ∈ h \ J, (1 - p i)) :=
        Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun J hJ ↦ hre l hl J hJ
    _ = ∑ J ∈ h.powerset, ∑ _j ∈ J, ((∏ i ∈ J, p i) * ∏ i ∈ h \ J, (1 - p i)) := by
        rw [← Finset.sum_biUnion (fun a _ b _ hab ↦
          Finset.disjoint_left.mpr fun J ha hb ↦ hab <|
            (Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)]
        congr 1
        ext J
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
          Finset.mem_powerset]
        exact ⟨fun ⟨_, _, hJ, _⟩ ↦ hJ, fun hJ ↦ ⟨J.card, Nat.lt_succ_of_le (Finset.card_le_card hJ),
          hJ, rfl⟩⟩
    _ = ∑ j ∈ h, ∑ J ∈ h.powerset.filter (fun J ↦ j ∈ J),
          ((∏ i ∈ J, p i) * ∏ i ∈ h \ J, (1 - p i)) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1; ext j
        simp [Finset.mem_powerset.mp hJ]
    _ = ∑ j ∈ h, p j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        let e : (h.erase j).powerset ≃ {J ∈ h.powerset | j ∈ J} :=
          { toFun := fun K ↦ ⟨insert j K.1, Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.insert_subset hj
                ((Finset.mem_powerset.mp K.2).trans (Finset.erase_subset j h))),
                Finset.mem_insert_self j K.1⟩⟩
            invFun := fun J ↦ ⟨J.1.erase j, Finset.mem_powerset.mpr
              (Finset.erase_subset_erase j (Finset.mem_powerset.mp (Finset.mem_filter.mp J.2).1))⟩
            left_inv := fun K ↦ Subtype.ext <| by
              have hnot : j ∉ K.1 := fun hm ↦
                Finset.notMem_erase j h ((Finset.mem_powerset.mp K.2) hm)
              exact Finset.erase_insert hnot
            right_inv := fun J ↦ Subtype.ext <|
              Finset.insert_erase (Finset.mem_filter.mp J.2).2 }
        rw [← Finset.sum_coe_sort (h.powerset.filter (fun J ↦ j ∈ J)), ← Equiv.sum_comp e]
        have hterm (K : Finset V) (hK : K ∈ (h.erase j).powerset) :
            (∏ i ∈ insert j K, p i) * ∏ i ∈ h \ insert j K, (1 - p i) =
              p j * ((∏ i ∈ K, p i) * ∏ i ∈ (h.erase j) \ K, (1 - p i)) := by
          have hjK : j ∉ K := fun hm ↦
            Finset.notMem_erase j h ((Finset.mem_powerset.mp hK) hm)
          have hsdiff : h \ insert j K = (h.erase j) \ K := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
            tauto
          rw [Finset.prod_insert hjK, hsdiff]; ring
        have hsum_eq : (∑ K : (h.erase j).powerset,
            (∏ i ∈ e K, p i) * ∏ i ∈ h \ e K, (1 - p i)) =
            p j * ∑ K ∈ (h.erase j).powerset,
              (∏ i ∈ K, p i) * ∏ i ∈ (h.erase j) \ K, (1 - p i) := by
          rw [Finset.mul_sum, ← Finset.sum_coe_sort (h.erase j).powerset]
          refine Finset.sum_congr rfl fun K _ ↦ hterm K.1 K.2
        rw [hsum_eq]
        have h1 : ∑ K ∈ (h.erase j).powerset, (∏ i ∈ K, p i) * ∏ i ∈ (h.erase j) \ K, (1 - p i) =
            1 := by
          have hp := Finset.prod_add (s := h.erase j) (f := p) (g := fun i ↦ 1 - p i)
          have hadd : ∏ i ∈ h.erase j, (p i + (1 - p i)) = 1 :=
            Finset.prod_eq_one fun i _ ↦ add_sub_cancel _ _
          rw [hadd] at hp
          exact hp.symm
        rw [h1, mul_one]

/-- Markov/moment bound for `psi`: when `p j ∈ [0, 1]` on `h` and `c₁ ≥ 1`,
`∑ l ∈ h.card + 1 with c₁ ≤ l, psi h l p ≤ (1 / c₁) * ∑ j ∈ h, p j`. -/
theorem sum_psi_filter_ge_le [DecidableEq V] {h : Finset V} {c₁ : ℕ} (hc₁ : 1 ≤ c₁)
    {p : V → ℝ} (hp : ∀ j ∈ h, 0 ≤ p j ∧ p j ≤ 1) :
    ∑ l ∈ (Finset.range (h.card + 1)).filter (c₁ ≤ ·), psi h l p ≤
      (1 / (c₁ : ℝ)) * ∑ j ∈ h, p j := by
  have hc1_pos : (0 : ℝ) < c₁ := Nat.cast_pos.mpr hc₁
  calc ∑ l ∈ (Finset.range (h.card + 1)).filter (c₁ ≤ ·), psi h l p
      ≤ ∑ l ∈ (Finset.range (h.card + 1)).filter (c₁ ≤ ·), ((l : ℝ) / c₁) * psi h l p := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hle : (1 : ℝ) ≤ (l : ℝ) / c₁ :=
          (one_le_div hc1_pos).mpr (Nat.cast_le.mpr (Finset.mem_filter.mp hl).2)
        have hnn := psi_nonneg l hp
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hle hnn
    _ ≤ ∑ l ∈ Finset.range (h.card + 1), ((l : ℝ) / c₁) * psi h l p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ ↦
          mul_nonneg (div_nonneg (Nat.cast_nonneg _) hc1_pos.le) (psi_nonneg l hp)
    _ = (1 / (c₁ : ℝ)) * ∑ l ∈ Finset.range (h.card + 1), (l : ℝ) * psi h l p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = (1 / (c₁ : ℝ)) * ∑ j ∈ h, p j := by rw [sum_mul_psi_eq_sum]

end PsiPoly

section Fields

variable {V : Type*}

/-- State-dependent instantaneous infection rate `λ_i(x)` (Equation (2.6) of `arXiv:2108.05451`,
`\label{eq:Xinf}`) on hypergraph `H` with inherent infectiousness `β` and rate function `f : ℕ → ℝ`.
-/
def infectionRate [Fintype V] [DecidableEq V] (H : Hypergraph V) (β : ℝ) (f : ℕ → ℝ)
    (x : V → Bool) (i : V) : ℝ :=
  β * ∑ h ∈ activeEdges H, incidenceEntry i h * f (∑ j ∈ h, if x j then 1 else 0)

theorem infectionRate_def [Fintype V] [DecidableEq V] (H : Hypergraph V) (β : ℝ) (f : ℕ → ℝ)
    (x : V → Bool) (i : V) :
    infectionRate H β f x i =
      β * ∑ h ∈ activeEdges H, incidenceEntry i h * f (∑ j ∈ h, if x j then 1 else 0) := rfl

theorem infectionRate_zero_state [Fintype V] [DecidableEq V] (H : Hypergraph V) (β : ℝ)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (i : V) :
    infectionRate H β f (fun _ ↦ false) i = 0 := by
  simp [infectionRate_def, hf0]

theorem infectionRate_nonneg [Fintype V] [DecidableEq V] (H : Hypergraph V) {β : ℝ} (hβ : 0 ≤ β)
    {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (x : V → Bool) (i : V) : 0 ≤ infectionRate H β f x i := by
  rw [infectionRate_def]
  exact mul_nonneg hβ (Finset.sum_nonneg fun h _ ↦ mul_nonneg (incidenceEntry_nonneg _ _) (hf _))

/-- First-order mean field vector field `g : EuclideanSpace ℝ V → EuclideanSpace ℝ V`
(Equations (3.4)--(3.5) of `arXiv:2108.05451`). -/
def mfField [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ) (f : ℕ → ℝ)
    (p : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦
    β * (∑ h ∈ activeEdges H,
      incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f l * psi h l p.ofLp) *
      (1 - p.ofLp i) - δ * p.ofLp i

@[simp]
theorem mfField_apply [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ) (f : ℕ → ℝ)
    (p : EuclideanSpace ℝ V) (i : V) :
    mfField H β δ f p i =
      β * (∑ h ∈ activeEdges H,
        incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f l * psi h l p.ofLp) *
        (1 - p.ofLp i) - δ * p.ofLp i := rfl

@[simp]
theorem mfField_zero [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ) {f : ℕ → ℝ}
    (hf0 : f 0 = 0) :
    mfField H β δ f 0 = 0 := by
  ext i
  rw [mfField_apply, PiLp.zero_apply]
  have hsum : ∀ h ∈ activeEdges H,
      ∑ l ∈ Finset.range (h.card + 1), f l * psi h l (fun _ ↦ 0) = 0 := fun h _ ↦
    Finset.sum_eq_zero fun l _ ↦ by
      by_cases hl : l = 0
      · subst hl; simp [hf0]
      · simp [psi_zero_vec, hl]
  have hzero : (0 : EuclideanSpace ℝ V).ofLp = fun _ ↦ 0 := rfl
  rw [hzero]
  have hs : ∑ h ∈ activeEdges H,
      incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f l * psi h l (fun _ ↦ 0) = 0 :=
    Finset.sum_eq_zero fun h hh ↦ by rw [hsum h hh, mul_zero]
  rw [hs]
  ring

/-- Quadratic upper-bound vector field `g̃` from Equation (4.4) of `arXiv:2108.05451`. -/
def upperField [Fintype V] (W : Matrix V V ℝ) (β δ c : ℝ) (p : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦ β * c * (W *ᵥ p.ofLp) i * (1 - p.ofLp i) - δ * p.ofLp i

@[simp]
theorem upperField_apply [Fintype V] (W : Matrix V V ℝ) (β δ c : ℝ) (p : EuclideanSpace ℝ V)
    (i : V) :
    upperField W β δ c p i = β * c * (W *ᵥ p.ofLp) i * (1 - p.ofLp i) - δ * p.ofLp i := rfl

@[simp]
theorem upperField_zero [Fintype V] (W : Matrix V V ℝ) (β δ c : ℝ) :
    upperField W β δ c 0 = 0 := by
  ext i
  rw [upperField_apply, PiLp.zero_apply]
  have hzero : (0 : EuclideanSpace ℝ V).ofLp = 0 := rfl
  rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]
  ring

/-- Alternative mean field vector field `ĝ` from Equation (6.2) of `arXiv:2108.05451`, which
passes the expectation inside `f`. -/
def altField [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ) (f : ℝ → ℝ)
    (p : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦
    β * (∑ h ∈ activeEdges H, incidenceEntry i h * f (∑ j ∈ h, p.ofLp j)) *
      (1 - p.ofLp i) - δ * p.ofLp i

@[simp]
theorem altField_apply [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ) (f : ℝ → ℝ)
    (p : EuclideanSpace ℝ V) (i : V) :
    altField H β δ f p i =
      β * (∑ h ∈ activeEdges H, incidenceEntry i h * f (∑ j ∈ h, p.ofLp j)) *
        (1 - p.ofLp i) - δ * p.ofLp i := rfl

/-- Multi-type partitioned mean field vector field from Equation (8.3) of `arXiv:2108.05451`. -/
def multiMfField [DecidableEq V] {ι : Type*} (S : Finset ι) (F : ι → Finset (Finset V))
    (f : ι → ℕ → ℝ) (β δ : ℝ) (p : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦
    β * (∑ s ∈ S, ∑ h ∈ F s,
      incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l p.ofLp) *
      (1 - p.ofLp i) - δ * p.ofLp i

@[simp]
theorem multiMfField_apply [DecidableEq V] {ι : Type*} (S : Finset ι) (F : ι → Finset (Finset V))
    (f : ι → ℕ → ℝ) (β δ : ℝ) (p : EuclideanSpace ℝ V) (i : V) :
    multiMfField S F f β δ p i =
      β * (∑ s ∈ S, ∑ h ∈ F s,
        incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l p.ofLp) *
        (1 - p.ofLp i) - δ * p.ofLp i := rfl

@[simp]
theorem multiMfField_zero [DecidableEq V] {ι : Type*} (S : Finset ι) (F : ι → Finset (Finset V))
    (f : ι → ℕ → ℝ) (β δ : ℝ) (hf0 : ∀ s ∈ S, f s 0 = 0) :
    multiMfField S F f β δ 0 = 0 := by
  ext i
  rw [multiMfField_apply, PiLp.zero_apply]
  have hzero : (0 : EuclideanSpace ℝ V).ofLp = fun _ ↦ 0 := rfl
  rw [hzero]
  have hsum : ∀ s ∈ S, ∑ h ∈ F s,
      incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l (fun _ ↦ 0) = 0 :=
    fun s hs ↦ Finset.sum_eq_zero fun h _ ↦ by
      have hi : ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l (fun _ ↦ 0) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          by_cases hl : l = 0
          · subst hl; simp [hf0 s hs]
          · simp [psi_zero_vec, hl]
      rw [hi, mul_zero]
  rw [Finset.sum_eq_zero hsum]
  ring

end Fields

section ScalarRates

/-- Peak per-capita infection constant `c_f = max_{1 ≤ m ≤ K} f(m) / m` (Definition 4.1 of
`arXiv:2108.05451`, defined over nonempty `{1, ..., max K 1}`). -/
def cfRate (K : ℕ) (f : ℕ → ℝ) : ℝ :=
  Finset.sup' (Finset.Icc 1 (max K 1))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right K 1⟩⟩
    (fun m ↦ f m / (m : ℝ)) ⊔ 0

theorem le_cfRate_mul {K : ℕ} {f : ℕ → ℝ} (hf0 : f 0 = 0) {m : ℕ} (hm : m ≤ K) :
    f m ≤ cfRate K f * (m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [hf0]
  · have hm_mem : m ∈ Finset.Icc 1 (max K 1) :=
      Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, hm.trans (le_max_left K 1)⟩
    have hsup : f m / (m : ℝ) ≤ cfRate K f :=
      (Finset.le_sup' (fun k ↦ f k / (k : ℝ)) hm_mem).trans (le_max_left _ _)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    exact (div_le_iff₀ hm_pos).mp hsup

theorem cfRate_nonneg (K : ℕ) (f : ℕ → ℝ) : 0 ≤ cfRate K f := le_max_right _ _

/-- Collective contagion step function `f(x) = c₂ * 1(x ≥ c₁)`. -/
def collectiveRate (c₁ : ℕ) (c₂ : ℝ) (x : ℕ) : ℝ :=
  if c₁ ≤ x then c₂ else 0

@[simp]
theorem collectiveRate_def (c₁ : ℕ) (c₂ : ℝ) (x : ℕ) :
    collectiveRate c₁ c₂ x = if c₁ ≤ x then c₂ else 0 := rfl

theorem collectiveRate_zero {c₁ : ℕ} (hc₁ : 1 ≤ c₁) (c₂ : ℝ) :
    collectiveRate c₁ c₂ 0 = 0 := by
  simp [collectiveRate, Nat.not_le_of_lt hc₁]

theorem collectiveRate_le_div_mul {c₁ : ℕ} (hc₁ : 1 ≤ c₁) {c₂ : ℝ} (hc₂ : 0 ≤ c₂) (x : ℕ) :
    collectiveRate c₁ c₂ x ≤ (c₂ / (c₁ : ℝ)) * (x : ℝ) := by
  by_cases hx : c₁ ≤ x
  · rw [collectiveRate, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
    have hc1_pos : (0 : ℝ) < c₁ := Nat.cast_pos.mpr hc₁
    have hle : (c₁ : ℝ) ≤ x := Nat.cast_le.mpr hx
    calc c₂ = (c₂ / c₁) * c₁ := by field_simp [hc1_pos.ne']
      _ ≤ (c₂ / c₁) * x := mul_le_mul_of_nonneg_left hle (div_nonneg hc₂ hc1_pos.le)
  · rw [collectiveRate, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
    exact mul_nonneg (div_nonneg hc₂ (Nat.cast_nonneg c₁)) (Nat.cast_nonneg x)

end ScalarRates

end BernoulliAndRates

section ConcavityDiscreteAPI

/-- If `f : ℝ → ℝ` is concave on `[0, ∞)` and `f 0 = 0`, then for every integer `m ≥ 1`,
`f(m) ≤ f(1) * m`. -/
theorem concaveOn_apply_nat_le_one_mul {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) : ∀ m : ℕ, f m ≤ f 1 * m
  | 0 => by simp [hf0]
  | m + 1 => by
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have hm0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by linarith
    have h1 := hf.neg.secant_mono (a := (0 : ℝ)) (x := (1 : ℝ)) (y := ((m + 1 : ℕ) : ℝ))
      (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr zero_le_one)
      (Set.mem_Ici.mpr hm0.le) one_ne_zero hm0.ne' hm1
    simp only [Pi.neg_apply, hf0, sub_zero, div_one, neg_zero] at h1
    have h2 : (f ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ≤ f 1 := by
      rw [neg_div] at h1
      linarith
    simpa [mul_comm] using (div_le_iff₀ hm0).mp h2

/-- Consecutive forward differences of a concave function on `[0, ∞)` are nonincreasing:
`f(m + 2) - f(m + 1) ≤ f(m + 1) - f(m)`. -/
theorem concaveOn_diff_antitone {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) (m : ℕ) :
    f ((m + 2 : ℕ) : ℝ) - f ((m + 1 : ℕ) : ℝ) ≤ f ((m + 1 : ℕ) : ℝ) - f (m : ℝ) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm2 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg (m + 2)
  have hlt1 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hlt2 : ((m + 1 : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
  have h := hf.neg.secant_mono (a := ((m + 1 : ℕ) : ℝ)) (x := (m : ℝ)) (y := ((m + 2 : ℕ) : ℝ))
    (Set.mem_Ici.mpr (Nat.cast_nonneg _)) (Set.mem_Ici.mpr hm0) (Set.mem_Ici.mpr hm2)
    hlt1.ne hlt2.ne' (hlt1.trans hlt2).le
  have hs1 : (m : ℝ) - ((m + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
  have hs2 : ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  simp only [Pi.neg_apply, hs1, hs2, div_one, div_neg] at h
  linarith

/-- If `f : ℝ → ℝ` is concave on `[0, ∞)` and `f 0 = 0`, then consecutive forward differences are
bounded above by `f 1`: `f (m + 1) - f m ≤ f 1` for all `m : ℕ`. -/
theorem concaveOn_succ_sub_le_one {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) : ∀ m : ℕ, f ((m + 1 : ℕ) : ℝ) - f (m : ℝ) ≤ f 1
  | 0 => by simp [hf0]
  | m + 1 => (concaveOn_diff_antitone hf m).trans (concaveOn_succ_sub_le_one hf hf0 m)

end ConcavityDiscreteAPI

section BoxInvarianceAndLipschitz

variable {V : Type*}

/-- `ODE.boxCube V l u` is closed under coordinatewise supremum `max`. -/
theorem boxCube_sup_closed (l u : ℝ) :
    ∀ x ∈ ODE.boxCube V l u, ∀ z ∈ ODE.boxCube V l u,
      (WithLp.toLp 2 (fun i ↦ max (x i) (z i))) ∈ ODE.boxCube V l u := by
  intro x hx z hz i
  exact ⟨le_max_of_le_left (hx i).1, max_le (hx i).2 (hz i).2⟩

/-- `mfField` points inward on every boundary face of the unit hypercube `ODE.boxCube V 0 1`
when `β ≥ 0`, `δ ≥ 0`, and `f ≥ 0` with `f 0 = 0`. -/
theorem mfField_inward_boxCube [Fintype V] [DecidableEq V] (H : Hypergraph V) {β δ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (p : EuclideanSpace ℝ V)
    (hp : p ∈ ODE.boxCube V 0 1) :
    (∀ i, p i = 0 → 0 ≤ mfField H β δ f p i) ∧
      (∀ i, p i = 1 → mfField H β δ f p i ≤ 0) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [mfField_apply, hi, sub_zero, mul_one, mul_zero, sub_zero]
    exact mul_nonneg hβ (Finset.sum_nonneg fun h _ ↦ mul_nonneg (incidenceEntry_nonneg _ _)
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hf l) (psi_nonneg l fun j _ ↦ hp j)))
  · rw [mfField_apply, hi, sub_self, mul_zero, zero_sub, mul_one]
    linarith

/-- `upperField` points inward on every boundary face of `ODE.boxCube V 0 1` when
`β ≥ 0`, `δ ≥ 0`, `c ≥ 0`, and `W` has nonnegative entries. -/
theorem upperField_inward_boxCube [Fintype V] {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {β δ c : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (p : EuclideanSpace ℝ V)
    (hp : p ∈ ODE.boxCube V 0 1) :
    (∀ i, p i = 0 → 0 ≤ upperField W β δ c p i) ∧
      (∀ i, p i = 1 → upperField W β δ c p i ≤ 0) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [upperField_apply, hi, sub_zero, mul_one, mul_zero, sub_zero]
    have hWp : 0 ≤ (W *ᵥ p.ofLp) i := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (hp j).1
    exact mul_nonneg (mul_nonneg hβ hc) hWp
  · rw [upperField_apply, hi, sub_self, mul_zero, zero_sub, mul_one]
    linarith

/-- `upperField` is quasimonotone (cooperative) on `ODE.boxCube V 0 1` when `β ≥ 0`, `c ≥ 0`,
and `W` has nonnegative entries. -/
theorem upperField_isQuasimonotoneOn_boxCube [Fintype V] {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {β δ c : ℝ} (hβ : 0 ≤ β) (hc : 0 ≤ c) :
    ODE.IsEuclideanQuasimonotoneOn (upperField W β δ c) (ODE.boxCube V 0 1) := by
  rw [ODE.isEuclideanQuasimonotoneOn_iff]
  intro x hx y _ i hxi hle
  rw [upperField_apply, upperField_apply, ← hxi]
  have hWx : (W *ᵥ x.ofLp) i ≤ (W *ᵥ y.ofLp) i :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hW i j)
  have h1x : 0 ≤ 1 - x.ofLp i := sub_nonneg.mpr (hx i).2
  have hbc : 0 ≤ β * c := mul_nonneg hβ hc
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWx hbc) h1x
  linarith

/-- `multiMfField` points inward on every boundary face of `ODE.boxCube V 0 1`. -/
theorem multiMfField_inward_boxCube [Finite V] [DecidableEq V] {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Finset V)) {f : ι → ℕ → ℝ} (hf : ∀ s ∈ S, ∀ m, 0 ≤ f s m)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (p : EuclideanSpace ℝ V)
    (hp : p ∈ ODE.boxCube V 0 1) :
    (∀ i, p i = 0 → 0 ≤ multiMfField S F f β δ p i) ∧
      (∀ i, p i = 1 → multiMfField S F f β δ p i ≤ 0) := by
  have := Fintype.ofFinite V
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [multiMfField_apply, hi, sub_zero, mul_one, mul_zero, sub_zero]
    exact mul_nonneg hβ (Finset.sum_nonneg fun s hs ↦ Finset.sum_nonneg fun h _ ↦
      mul_nonneg (incidenceEntry_nonneg _ _)
        (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hf s hs l) (psi_nonneg l fun j _ ↦ hp j)))
  · rw [multiMfField_apply, hi, sub_self, mul_zero, zero_sub, mul_one]
    linarith

/-- Splitting `psi h l p` at any vertex `v ∈ h` via Pascal's recurrence on Bernoulli events. -/
theorem psi_insert [DecidableEq V] {v : V} {h' : Finset V} (hv : v ∉ h') (l : ℕ) (p : V → ℝ) :
    psi (insert v h') l p =
      (1 - p v) * psi h' l p + if l = 0 then 0 else p v * psi h' (l - 1) p := by
  cases l with
  | zero =>
    simp [psi_zero, Finset.prod_insert hv]
  | succ l =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [psi_def, Finset.powersetCard_succ_insert hv, Finset.sum_union]
    · have h1 : ∑ J ∈ h'.powersetCard (l + 1),
          (∏ j ∈ J, p j) * ∏ j ∈ insert v h' \ J, (1 - p j) =
          (1 - p v) * psi h' (l + 1) p := by
        rw [psi_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hvJ : v ∉ J := fun hm ↦ hv ((Finset.mem_powersetCard.mp hJ).1 hm)
        have hsd : insert v h' \ J = insert v (h' \ J) := Finset.insert_sdiff_of_notMem _ hvJ
        have hvsd : v ∉ h' \ J := fun hm ↦ hv (Finset.mem_sdiff.mp hm).1
        rw [hsd, Finset.prod_insert hvsd]; ring
      have h2 : ∑ J ∈ (h'.powersetCard l).image (insert v),
          (∏ j ∈ J, p j) * ∏ j ∈ insert v h' \ J, (1 - p j) =
          p v * psi h' l p := by
        rw [Finset.sum_image (fun A hA B hB hab ↦ by
          have hvA : v ∉ A := fun hm ↦ hv ((Finset.mem_powersetCard.mp hA).1 hm)
          have hvB : v ∉ B := fun hm ↦ hv ((Finset.mem_powersetCard.mp hB).1 hm)
          have h := congrArg (fun S ↦ Finset.erase S v) hab
          simpa [Finset.erase_insert hvA, Finset.erase_insert hvB] using h)]
        rw [psi_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hvJ : v ∉ J := fun hm ↦ hv ((Finset.mem_powersetCard.mp hJ).1 hm)
        have hsd : insert v h' \ insert v J = h' \ J := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hnx⟩
            · exact (hnx (Or.inl rfl)).elim
            · exact ⟨hx, fun hxJ ↦ hnx (Or.inr hxJ)⟩
          · rintro ⟨hx, hnx⟩
            refine ⟨Or.inr hx, fun hxJ ↦ ?_⟩
            rcases hxJ with rfl | hxJ
            · exact hv hx
            · exact hnx hxJ
        rw [Finset.prod_insert hvJ, hsd]; ring
      rw [h1, h2]
    · rw [Finset.disjoint_left]
      intro J hJ1 hJ2
      rw [Finset.mem_image] at hJ2
      rcases hJ2 with ⟨K, _, rfl⟩
      exact hv ((Finset.mem_powersetCard.mp hJ1).1 (Finset.mem_insert_self v K))

/-- Coordinatewise Lipschitz bound for `psi h l` on `ODE.boxCube V 0 1`. -/
theorem abs_psi_sub_psi_le [DecidableEq V] (h : Finset V) (l : ℕ) {p q : V → ℝ}
    (hp : ∀ j ∈ h, 0 ≤ p j ∧ p j ≤ 1) (hq : ∀ j ∈ h, 0 ≤ q j ∧ q j ≤ 1) :
    |psi h l p - psi h l q| ≤ ∑ j ∈ h, |p j - q j| := by
  induction h using Finset.induction generalizing l with
  | empty =>
    have hEq : psi (∅ : Finset V) l p = psi (∅ : Finset V) l q := by
      cases l with
      | zero => simp [psi_zero]
      | succ l => simp only [psi_eq_zero_of_lt (by simp : (∅ : Finset V).card < l + 1)]
    rw [hEq, sub_self, abs_zero]
    exact le_refl 0
  | insert v h' hv ih =>
    have hpv := hp v (Finset.mem_insert_self v h')
    have hqv := hq v (Finset.mem_insert_self v h')
    have hp' : ∀ j ∈ h', 0 ≤ p j ∧ p j ≤ 1 := fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)
    have hq' : ∀ j ∈ h', 0 ≤ q j ∧ q j ≤ 1 := fun j hj ↦ hq j (Finset.mem_insert_of_mem hj)
    rw [psi_insert hv l p, psi_insert hv l q, Finset.sum_insert hv]
    cases l with
    | zero =>
      simp only [↓reduceIte, add_zero]
      have hdiff : (1 - p v) * psi h' 0 p - (1 - q v) * psi h' 0 q =
          (1 - p v) * (psi h' 0 p - psi h' 0 q) + (q v - p v) * psi h' 0 q := by ring
      rw [hdiff]
      have htri := abs_add_le ((1 - p v) * (psi h' 0 p - psi h' 0 q)) ((q v - p v) * psi h' 0 q)
      have ha1 : |(1 - p v) * (psi h' 0 p - psi h' 0 q)| ≤ |psi h' 0 p - psi h' 0 q| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hpv.2)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hpv.1])
      have ha2 : |(q v - p v) * psi h' 0 q| ≤ |p v - q v| := by
        rw [abs_mul, abs_sub_comm (q v) (p v),
          abs_of_nonneg (psi_nonneg 0 hq')]
        exact mul_le_of_le_one_right (abs_nonneg _) (psi_le_one hq')
      linarith [ih 0 hp' hq']
    | succ l =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hsplit : (1 - p v) * psi h' (l + 1) p + p v * psi h' l p -
          ((1 - q v) * psi h' (l + 1) q + q v * psi h' l q) =
          ((1 - p v) * (psi h' (l + 1) p - psi h' (l + 1) q) + p v * (psi h' l p - psi h' l q)) +
            (p v - q v) * (psi h' l q - psi h' (l + 1) q) := by ring
      rw [hsplit]
      have htri1 := abs_add_le
        ((1 - p v) * (psi h' (l + 1) p - psi h' (l + 1) q) + p v * (psi h' l p - psi h' l q))
        ((p v - q v) * (psi h' l q - psi h' (l + 1) q))
      have htri2 := abs_add_le
        ((1 - p v) * (psi h' (l + 1) p - psi h' (l + 1) q))
        (p v * (psi h' l p - psi h' l q))
      have hterm1 : |(1 - p v) * (psi h' (l + 1) p - psi h' (l + 1) q)| ≤
          (1 - p v) * ∑ j ∈ h', |p j - q j| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hpv.2)]
        exact mul_le_mul_of_nonneg_left (ih (l + 1) hp' hq') (sub_nonneg.mpr hpv.2)
      have hterm2 : |p v * (psi h' l p - psi h' l q)| ≤ p v * ∑ j ∈ h', |p j - q j| := by
        rw [abs_mul, abs_of_nonneg hpv.1]
        exact mul_le_mul_of_nonneg_left (ih l hp' hq') hpv.1
      have hterm3 : |(p v - q v) * (psi h' l q - psi h' (l + 1) q)| ≤ |p v - q v| := by
        rw [abs_mul]
        have hbd : |psi h' l q - psi h' (l + 1) q| ≤ 1 := by
          have h1 := psi_nonneg l hq'
          have h2 := psi_le_one (l := l) hq'
          have h3 := psi_nonneg (l + 1) hq'
          have h4 := psi_le_one (l := l + 1) hq'
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact mul_le_of_le_one_right (abs_nonneg _) hbd
      have hconvex : (1 - p v) * ∑ j ∈ h', |p j - q j| + p v * ∑ j ∈ h', |p j - q j| =
          ∑ j ∈ h', |p j - q j| := by ring
      linarith

private lemma l1_norm_le_sqrt_card_mul_norm [Fintype V] (v : V → ℝ) :
    ∑ j : V, |v j| ≤ Real.sqrt (Fintype.card V) * ‖WithLp.toLp 2 v‖ := by
  have h1 := real_inner_le_norm (WithLp.toLp 2 fun _ : V ↦ (1 : ℝ))
    (WithLp.toLp 2 fun j ↦ |v j|)
  have h2 : ‖(WithLp.toLp 2 fun _ : V ↦ (1 : ℝ) : EuclideanSpace ℝ V)‖ =
      Real.sqrt (Fintype.card V) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    simp
  have h3 : ‖(WithLp.toLp 2 fun j : V ↦ |v j| : EuclideanSpace ℝ V)‖ = ‖WithLp.toLp 2 v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 v))]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by simp [sq_abs]
  have h4 : inner ℝ (WithLp.toLp 2 fun _ : V ↦ (1 : ℝ) : EuclideanSpace ℝ V)
      (WithLp.toLp 2 fun j ↦ |v j|) = ∑ j : V, |v j| := by
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply]
  rw [h4, h2, h3] at h1; linarith

private lemma norm_sub_le_of_coord_lipschitz [Fintype V]
    {v : EuclideanSpace ℝ V → EuclideanSpace ℝ V} {D : Set (EuclideanSpace ℝ V)}
    (C : ℝ) (hC : 0 ≤ C)
    (hcoord : ∀ x ∈ D, ∀ y ∈ D, ∀ i : V, |v x i - v y i| ≤ C * ‖x - y‖) :
    LipschitzOnWith ((Real.sqrt (Fintype.card V) * C).toNNReal) v D := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hL : 0 ≤ Real.sqrt (Fintype.card V) * C := by positivity
  rw [Real.coe_toNNReal _ hL, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)), EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ i : V, (v x - v y) i ^ 2 ≤
      ∑ _i : V, (C * ‖x - y‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    have hci := hcoord x hx y hy i
    rw [PiLp.sub_apply]
    exact sq_le_sq' (by linarith [abs_le.mp hci]) (le_trans (le_abs_self _) hci)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  calc ∑ i : V, (v x - v y) i ^ 2
      ≤ (Fintype.card V : ℝ) * (C * ‖x - y‖) ^ 2 := hsum
    _ = ((Real.sqrt (Fintype.card V) * C) * ‖x - y‖) ^ 2 := by
        have hsq : Real.sqrt (Fintype.card V) ^ 2 = (Fintype.card V : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        nlinarith [hsq]

/-- `upperField W β δ c` is Lipschitz on `ODE.boxCube V 0 1`. -/
theorem lipschitzOnWith_upperField [Fintype V] (W : Matrix V V ℝ) (β δ c : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (upperField W β δ c) (ODE.boxCube V 0 1) := by
  let M : ℝ := |β * c| * ((∑ i : V, ∑ j : V, |W i j|) * Real.sqrt (Fintype.card V) +
    ∑ i : V, ∑ j : V, |W i j|) + |δ|
  have hM : 0 ≤ M := by positivity
  refine ⟨_, norm_sub_le_of_coord_lipschitz M hM fun x hx y hy i ↦ ?_⟩
  have hl1 : ∑ j : V, |x.ofLp j - y.ofLp j| ≤ Real.sqrt (Fintype.card V) * ‖x - y‖ := by
    have hs := l1_norm_le_sqrt_card_mul_norm (fun j ↦ x.ofLp j - y.ofLp j)
    have hvec : WithLp.toLp 2 (fun j ↦ x.ofLp j - y.ofLp j) = x - y := by ext j; rfl
    rwa [hvec] at hs
  have hWx_bd : |(W *ᵥ x.ofLp) i| ≤ ∑ k : V, ∑ j : V, |W k j| := by
    rw [Matrix.mulVec, dotProduct]
    calc |∑ j : V, W i j * x.ofLp j|
        ≤ ∑ j : V, |W i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : V, |W i j| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hx j).1]
          exact mul_le_of_le_one_right (abs_nonneg _) (hx j).2
      _ ≤ ∑ k : V, ∑ j : V, |W k j| :=
          Finset.single_le_sum (f := fun k ↦ ∑ j : V, |W k j|)
            (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hW_diff : |(W *ᵥ x.ofLp) i - (W *ᵥ y.ofLp) i| ≤
      (∑ k : V, ∑ j : V, |W k j|) * Real.sqrt (Fintype.card V) * ‖x - y‖ := by
    have heq : (W *ᵥ x.ofLp) i - (W *ᵥ y.ofLp) i = ∑ j : V, W i j * (x.ofLp j - y.ofLp j) := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [heq]
    calc |∑ j : V, W i j * (x.ofLp j - y.ofLp j)|
        ≤ ∑ j : V, |W i j * (x.ofLp j - y.ofLp j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : V, (∑ k : V, ∑ m : V, |W k m|) * |x.ofLp j - y.ofLp j| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact (Finset.single_le_sum (f := fun j ↦ |W i j|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (f := fun k ↦ ∑ m : V, |W k m|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      _ = (∑ k : V, ∑ m : V, |W k m|) * ∑ j : V, |x.ofLp j - y.ofLp j| := by rw [← Finset.mul_sum]
      _ ≤ (∑ k : V, ∑ m : V, |W k m|) * (Real.sqrt (Fintype.card V) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hl1 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            abs_nonneg _)
      _ = (∑ k : V, ∑ j : V, |W k j|) * Real.sqrt (Fintype.card V) * ‖x - y‖ := by ring
  have hxi : |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
  have h1y : |1 - y.ofLp i| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hy i).2)]; linarith [(hy i).1]
  rw [upperField_apply, upperField_apply]
  have hid : (β * c * (W *ᵥ x.ofLp) i * (1 - x.ofLp i) - δ * x.ofLp i) -
      (β * c * (W *ᵥ y.ofLp) i * (1 - y.ofLp i) - δ * y.ofLp i) =
      (β * c) * (((W *ᵥ x.ofLp) i - (W *ᵥ y.ofLp) i) * (1 - y.ofLp i) +
        (W *ᵥ x.ofLp) i * (y.ofLp i - x.ofLp i)) - δ * (x.ofLp i - y.ofLp i) := by ring
  rw [hid]
  calc |(β * c) * (((W *ᵥ x.ofLp) i - (W *ᵥ y.ofLp) i) * (1 - y.ofLp i) +
          (W *ᵥ x.ofLp) i * (y.ofLp i - x.ofLp i)) - δ * (x.ofLp i - y.ofLp i)|
      ≤ |β * c| * (|(W *ᵥ x.ofLp) i - (W *ᵥ y.ofLp) i| * |1 - y.ofLp i| +
          |(W *ᵥ x.ofLp) i| * |x.ofLp i - y.ofLp i|) + |δ| * |x.ofLp i - y.ofLp i| := by
        have h1 := abs_sub
          ((β * c) * (((W *ᵥ x.ofLp) i - (W *ᵥ y.ofLp) i) * (1 - y.ofLp i) +
            (W *ᵥ x.ofLp) i * (y.ofLp i - x.ofLp i)))
          (δ * (x.ofLp i - y.ofLp i))
        have h2 := abs_add_le
          (((W *ᵥ x.ofLp) i - (W *ᵥ y.ofLp) i) * (1 - y.ofLp i))
          ((W *ᵥ x.ofLp) i * (y.ofLp i - x.ofLp i))
        rw [abs_mul (β * c), abs_mul δ] at h1
        rw [abs_mul ((W *ᵥ x.ofLp) i - (W *ᵥ y.ofLp) i),
          abs_mul ((W *ᵥ x.ofLp) i), abs_sub_comm (y.ofLp i) (x.ofLp i)] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (β * c))
        linarith
    _ ≤ |β * c| * (((∑ k : V, ∑ j : V, |W k j|) * Real.sqrt (Fintype.card V) * ‖x - y‖) * 1 +
          (∑ k : V, ∑ j : V, |W k j|) * ‖x - y‖) + |δ| * ‖x - y‖ := by
        gcongr
    _ = M * ‖x - y‖ := by dsimp [M]; ring

/-- `multiMfField S F f β δ` is Lipschitz on `ODE.boxCube V 0 1`. -/
theorem lipschitzOnWith_multiMfField [Fintype V] [DecidableEq V] {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Finset V)) (f : ι → ℕ → ℝ) (β δ : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (multiMfField S F f β δ) (ODE.boxCube V 0 1) := by
  let A : ℝ := ∑ s ∈ S, ∑ h ∈ F s, ∑ l ∈ Finset.range (h.card + 1), |f s l|
  let M : ℝ := |β| * (A * Real.sqrt (Fintype.card V) + A) + |δ|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM : 0 ≤ M := by positivity
  refine ⟨_, norm_sub_le_of_coord_lipschitz M hM fun x hx y hy i ↦ ?_⟩
  have hl1 : ∑ j : V, |x.ofLp j - y.ofLp j| ≤ Real.sqrt (Fintype.card V) * ‖x - y‖ := by
    have hs := l1_norm_le_sqrt_card_mul_norm (fun j ↦ x.ofLp j - y.ofLp j)
    have hvec : WithLp.toLp 2 (fun j ↦ x.ofLp j - y.ofLp j) = x - y := by ext j; rfl
    rwa [hvec] at hs
  have hxi : |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
  have h1y : |1 - y.ofLp i| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hy i).2)]; linarith [(hy i).1]
  let Sx : ℝ := ∑ s ∈ S, ∑ h ∈ F s,
    incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l x.ofLp
  let Sy : ℝ := ∑ s ∈ S, ∑ h ∈ F s,
    incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l y.ofLp
  have hSx_bd : |Sx| ≤ A := calc
    |Sx| ≤ ∑ s ∈ S, |∑ h ∈ F s,
        incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l x.ofLp| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ S, ∑ h ∈ F s,
        |incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l x.ofLp| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ S, ∑ h ∈ F s, ∑ l ∈ Finset.range (h.card + 1), |f s l| := by
        refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun h _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (incidenceEntry_nonneg _ _)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (incidenceEntry_le_one _ _)).trans ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (psi_nonneg l fun j _ ↦ hx j)]
        exact mul_le_of_le_one_right (abs_nonneg _) (psi_le_one fun j _ ↦ hx j)
  have hS_diff : |Sx - Sy| ≤ A * Real.sqrt (Fintype.card V) * ‖x - y‖ := by
    have heq : Sx - Sy = ∑ s ∈ S, ∑ h ∈ F s, incidenceEntry i h *
        ∑ l ∈ Finset.range (h.card + 1), f s l * (psi h l x.ofLp - psi h l y.ofLp) := by
      simp only [Sx, Sy, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [heq]
    calc |∑ s ∈ S, ∑ h ∈ F s, incidenceEntry i h *
          ∑ l ∈ Finset.range (h.card + 1), f s l * (psi h l x.ofLp - psi h l y.ofLp)|
        ≤ ∑ s ∈ S, ∑ h ∈ F s, |incidenceEntry i h *
            ∑ l ∈ Finset.range (h.card + 1), f s l * (psi h l x.ofLp - psi h l y.ofLp)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ s ∈ S, ∑ h ∈ F s, ∑ l ∈ Finset.range (h.card + 1),
            |f s l| * (Real.sqrt (Fintype.card V) * ‖x - y‖) := by
          refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun h _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (incidenceEntry_nonneg _ _)]
          refine (mul_le_of_le_one_left (abs_nonneg _) (incidenceEntry_le_one _ _)).trans ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (abs_psi_sub_psi_le h l (fun j _ ↦ hx j) (fun j _ ↦ hy j)).trans
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ ↦ abs_nonneg _)).trans hl1)
      _ = A * Real.sqrt (Fintype.card V) * ‖x - y‖ := by
          simp_rw [← Finset.sum_mul]; dsimp [A]; ring
  rw [multiMfField_apply, multiMfField_apply]
  change |(β * Sx * (1 - x.ofLp i) - δ * x.ofLp i) - (β * Sy * (1 - y.ofLp i) - δ * y.ofLp i)| ≤ _
  have hid : (β * Sx * (1 - x.ofLp i) - δ * x.ofLp i) -
      (β * Sy * (1 - y.ofLp i) - δ * y.ofLp i) =
      β * ((Sx - Sy) * (1 - y.ofLp i) + Sx * (y.ofLp i - x.ofLp i)) -
        δ * (x.ofLp i - y.ofLp i) := by ring
  rw [hid]
  calc |β * ((Sx - Sy) * (1 - y.ofLp i) + Sx * (y.ofLp i - x.ofLp i)) -
          δ * (x.ofLp i - y.ofLp i)|
      ≤ |β| * (|Sx - Sy| * |1 - y.ofLp i| + |Sx| * |x.ofLp i - y.ofLp i|) +
          |δ| * |x.ofLp i - y.ofLp i| := by
        calc _ ≤ |β * ((Sx - Sy) * (1 - y.ofLp i) + Sx * (y.ofLp i - x.ofLp i))| +
              |δ * (x.ofLp i - y.ofLp i)| := abs_sub _ _
          _ = |β| * |(Sx - Sy) * (1 - y.ofLp i) + Sx * (y.ofLp i - x.ofLp i)| +
              |δ| * |x.ofLp i - y.ofLp i| := by rw [abs_mul, abs_mul]
          _ ≤ |β| * (|(Sx - Sy) * (1 - y.ofLp i)| + |Sx * (y.ofLp i - x.ofLp i)|) +
              |δ| * |x.ofLp i - y.ofLp i| := by gcongr; exact abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_sub_comm (y.ofLp i) (x.ofLp i)]
    _ ≤ |β| * ((A * Real.sqrt (Fintype.card V) * ‖x - y‖) * 1 + A * ‖x - y‖) + |δ| * ‖x - y‖ := by
        gcongr
    _ = M * ‖x - y‖ := by dsimp [M]; ring

/-- `mfField H β δ f` is Lipschitz on `ODE.boxCube V 0 1` (single-type specialization). -/
theorem lipschitzOnWith_mfField [Fintype V] [DecidableEq V] (H : Hypergraph V)
    (β δ : ℝ) (f : ℕ → ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (mfField H β δ f) (ODE.boxCube V 0 1) := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_multiMfField ({()} : Finset Unit)
    (fun _ ↦ activeEdges H) (fun _ ↦ f) β δ
  refine ⟨L, fun p hp q hq ↦ ?_⟩
  have heq : ∀ x : EuclideanSpace ℝ V, mfField H β δ f x =
      multiMfField ({()} : Finset Unit) (fun _ ↦ activeEdges H) (fun _ ↦ f) β δ x :=
    fun x ↦ by ext i; simp [multiMfField_apply, mfField_apply]
  rw [heq p, heq q]
  exact hL hp hq

end BoxInvarianceAndLipschitz

end Papers.arxiv_2108_05451

end
