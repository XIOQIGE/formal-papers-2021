module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiwei Guo, Orcun Karaca, Sepide Azhdari,
   Maryam Kamgarpour, Giancarlo Ferrari-Trecate, "Actuator Placement for Structural
   Controllability beyond Strong Connectivity and towards Robustness", arXiv:2104.01850,
   https://arxiv.org/abs/2104.01850. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01850.SourceSCC

/-!
# Robust Backup Actuator Definitions and Basic Properties

This module formalizes the foundational definitions and basic properties for robust backup actuator
placement in Section IV (``) of Guo, Karaca, Azhdari,
Kamgarpour, and Ferrari-Trecate (`arXiv:2104.01850`) under standard Lean axioms:

1. **Essential primary actuators (`root.tex` lines 406–411, Assumption 2)**:
   `IsEssentialActuator` and `HasEssentialActuator` (existence of an essential primary actuator
   `v ∈ S` whose removal violates structural controllability of `(A, B(S \ {v}))`).
2. **DFR and feasible backup positions (Definition 4, `root.tex` lines 417–419)**:
   `IsDFRBackup`, `IsFeasibleBackup`, `IsMatrixFeasibleBackup`, the DFR backup set
   `dfrBackupSet` ($\mathcal{D}(v_{\mathrm{off}})$), and the feasible backup set
   `feasibleBackupSet` ($\mathcal{F}(v_{\mathrm{off}})$).
3. **Basic backup set properties and non-essential remark (`root.tex` lines 437–441)**:
   `feasibleBackupSet_subset_dfrBackupSet`, `self_mem_dfrBackupSet`,
   `self_mem_feasibleBackupSet`, `dfrBackupSet_eq_univ_of_maxMatchingCard_erase`, and
   `dfrBackupSet_eq_univ_of_isRightPerfectMatching_erase`.

## Main declarations

* `IsEssentialActuator`, `isEssentialActuator_def`, `HasEssentialActuator`,
  `hasEssentialActuator_def`.
* `IsDFRBackup`, `isDFRBackup_def`, `IsFeasibleBackup`, `isFeasibleBackup_def`,
  `IsMatrixFeasibleBackup`, `isMatrixFeasibleBackup_def`.
* `dfrBackupSet`, `dfrBackupSet_def`, `mem_dfrBackupSet`, `feasibleBackupSet`,
  `feasibleBackupSet_def`, `mem_feasibleBackupSet`.
* `feasibleBackupSet_subset_dfrBackupSet`, `self_mem_dfrBackupSet`,
  `self_mem_feasibleBackupSet`, `dfrBackupSet_eq_univ_of_maxMatchingCard_erase`,
  `dfrBackupSet_eq_univ_of_isRightPerfectMatching_erase`.

## Source correspondence

* `root.tex`, Section IV (``):
  * Assumption 2 (``, `root.tex` lines 406–409): `HasEssentialActuator`.
  * Essential primary actuator (`root.tex` line 411): `IsEssentialActuator`.
  * Definition 4 (`root.tex` lines 417–419): `IsDFRBackup`, `IsFeasibleBackup`,
    `IsMatrixFeasibleBackup`.
  * Remark after Theorem 1 (`root.tex` lines 437–441):
    `dfrBackupSet_eq_univ_of_maxMatchingCard_erase`,
    `dfrBackupSet_eq_univ_of_isRightPerfectMatching_erase`, `self_mem_dfrBackupSet`.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix

namespace Papers.arxiv_2104_01850

/-! ### Definition 4: DFR and feasible backup positions -/

section BackupDefinitions
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A primary actuator `v ∈ S` is *essential* if removing it destroys structural
controllability (`root.tex` line 411). -/
def IsEssentialActuator (A : Matrix V V ℝ) (S : Finset V) (v : V) : Prop :=
  v ∈ S ∧ ¬ IsStructurallyControllable A (actuatorMatrix (S.erase v))

/-- Definitional unfolding of `IsEssentialActuator`. -/
lemma isEssentialActuator_def (A : Matrix V V ℝ) (S : Finset V) (v : V) :
    IsEssentialActuator A S v =
      (v ∈ S ∧ ¬ IsStructurallyControllable A (actuatorMatrix (S.erase v))) := by
  unfold IsEssentialActuator; rfl

/-- **Assumption 2 (``)**: there exists at least one essential primary
actuator `v ∈ S` whose failure violates structural controllability of `(A, B(S \ {v}))`. -/
def HasEssentialActuator (A : Matrix V V ℝ) (S : Finset V) : Prop :=
  ∃ v, IsEssentialActuator A S v

/-- Definitional unfolding of `HasEssentialActuator`. -/
lemma hasEssentialActuator_def (A : Matrix V V ℝ) (S : Finset V) :
    HasEssentialActuator A S = ∃ v, IsEssentialActuator A S v := by
  unfold HasEssentialActuator; rfl

/-- **Definition 4 (DFR backup)**: a node `v` is a *dilation-freeness-recovering (DFR)* backup
position for `v_off ∈ S` if replacing `v_off` with `v` preserves dilation-freeness. -/
def IsDFRBackup (D : Digraph V) (S : Finset V) (v_off v : V) : Prop :=
  IsDilationFree D (insert v (S.erase v_off))

/-- Definitional unfolding of `IsDFRBackup`. -/
lemma isDFRBackup_def (D : Digraph V) (S : Finset V) (v_off v : V) :
    IsDFRBackup D S v_off v = IsDilationFree D (insert v (S.erase v_off)) := by
  unfold IsDFRBackup; rfl

/-- **Definition 4 (Feasible backup, graph form)**: a node `v` is a *feasible* backup position for
`v_off ∈ S` if replacing `v_off` with `v` preserves both accessibility and dilation-freeness. -/
def IsFeasibleBackup (D : Digraph V) (S : Finset V) (v_off v : V) : Prop :=
  IsAccessible D (insert v (S.erase v_off)) ∧ IsDilationFree D (insert v (S.erase v_off))

/-- Definitional unfolding of `IsFeasibleBackup`. -/
lemma isFeasibleBackup_def (D : Digraph V) (S : Finset V) (v_off v : V) :
    IsFeasibleBackup D S v_off v =
      (IsAccessible D (insert v (S.erase v_off)) ∧
        IsDilationFree D (insert v (S.erase v_off))) := by
  unfold IsFeasibleBackup; rfl

/-- **Definition 4 (Feasible backup, matrix form)**: `(A, B((S \ {v_off}) ∪ {v}))` is
structurally controllable. -/
def IsMatrixFeasibleBackup (A : Matrix V V ℝ) (S : Finset V) (v_off v : V) : Prop :=
  IsStructurallyControllable A (actuatorMatrix (insert v (S.erase v_off)))

/-- Definitional unfolding of `IsMatrixFeasibleBackup`. -/
lemma isMatrixFeasibleBackup_def (A : Matrix V V ℝ) (S : Finset V) (v_off v : V) :
    IsMatrixFeasibleBackup A S v_off v =
      IsStructurallyControllable A (actuatorMatrix (insert v (S.erase v_off))) := by
  unfold IsMatrixFeasibleBackup; rfl

/-- The DFR backup position set $\mathcal{D}(v_{\mathrm{off}})$ for `v_off`. -/
noncomputable def dfrBackupSet (D : Digraph V) (S : Finset V) (v_off : V) : Finset V :=
  @Finset.filter V (IsDFRBackup D S v_off) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `dfrBackupSet`. -/
lemma dfrBackupSet_def (D : Digraph V) (S : Finset V) (v_off : V) :
    dfrBackupSet D S v_off =
      @Finset.filter V (IsDFRBackup D S v_off) (Classical.decPred _) Finset.univ := by
  unfold dfrBackupSet; rfl

/-- Membership characterization for `dfrBackupSet`. -/
@[simp, grind =]
theorem mem_dfrBackupSet {D : Digraph V} {S : Finset V} {v_off v : V} :
    v ∈ dfrBackupSet D S v_off ↔ IsDFRBackup D S v_off v := by
  rw [dfrBackupSet_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The feasible backup position set $\mathcal{F}(v_{\mathrm{off}})$ for `v_off`. -/
noncomputable def feasibleBackupSet (D : Digraph V) (S : Finset V) (v_off : V) : Finset V :=
  @Finset.filter V (IsFeasibleBackup D S v_off) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `feasibleBackupSet`. -/
lemma feasibleBackupSet_def (D : Digraph V) (S : Finset V) (v_off : V) :
    feasibleBackupSet D S v_off =
      @Finset.filter V (IsFeasibleBackup D S v_off) (Classical.decPred _) Finset.univ := by
  unfold feasibleBackupSet; rfl

/-- Membership characterization for `feasibleBackupSet`. -/
@[simp, grind =]
theorem mem_feasibleBackupSet {D : Digraph V} {S : Finset V} {v_off v : V} :
    v ∈ feasibleBackupSet D S v_off ↔ IsFeasibleBackup D S v_off v := by
  rw [feasibleBackupSet_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every feasible backup position is a DFR backup position:
$\mathcal{F}(v_{\mathrm{off}}) \subseteq \mathcal{D}(v_{\mathrm{off}})$. -/
theorem feasibleBackupSet_subset_dfrBackupSet (D : Digraph V) (S : Finset V) (v_off : V) :
    feasibleBackupSet D S v_off ⊆ dfrBackupSet D S v_off := by
  intro v hv
  rw [mem_feasibleBackupSet, isFeasibleBackup_def] at hv
  exact mem_dfrBackupSet.mpr ((isDFRBackup_def D S v_off v).mpr hv.2)

/-- When `(D, S)` is dilation-free and `v_off ∈ S`, `v_off ∈ 𝒟(v_off)`. -/
theorem self_mem_dfrBackupSet {D : Digraph V} {S : Finset V} {v_off : V}
    (hdf : IsDilationFree D S) (hv : v_off ∈ S) :
    v_off ∈ dfrBackupSet D S v_off := by
  rw [mem_dfrBackupSet, isDFRBackup_def, Finset.insert_erase hv]
  exact hdf

/-- When `(D, S)` is accessible and dilation-free and `v_off ∈ S`, `v_off ∈ ℱ(v_off)`. -/
theorem self_mem_feasibleBackupSet {D : Digraph V} {S : Finset V} {v_off : V}
    (hacc : IsAccessible D S) (hdf : IsDilationFree D S) (hv : v_off ∈ S) :
    v_off ∈ feasibleBackupSet D S v_off := by
  rw [mem_feasibleBackupSet, isFeasibleBackup_def, Finset.insert_erase hv]
  exact ⟨hacc, hdf⟩

/-- **Remark after Theorem 1**: if $\mathcal{H}_b(S \setminus \{v_{\mathrm{off}}\})$ admits a
perfect matching, then $v_{\mathrm{off}}$ is not essential for dilation-freeness and every node
$v \in V$ belongs to $\mathcal{D}(v_{\mathrm{off}})$. -/
theorem dfrBackupSet_eq_univ_of_maxMatchingCard_erase {D : Digraph V} {S : Finset V} {v_off : V}
    (hperf : maxMatchingCard D (S.erase v_off) = Fintype.card V) :
    dfrBackupSet D S v_off = Finset.univ := by
  have hdf : IsDilationFree D (S.erase v_off) :=
    (isDilationFree_iff_maxMatchingCard_eq D (S.erase v_off)).mpr hperf
  ext v
  simp only [mem_dfrBackupSet, isDFRBackup_def, Finset.mem_univ, iff_true]
  exact hdf.mono (Finset.subset_insert v (S.erase v_off))

/-- **Remark after Theorem 1 (right-perfect matching form)**: if `M₁` is a right-perfect
matching in $\mathcal{H}_b(S \setminus \{v_{\mathrm{off}}\})$, then every node $v \in V$ belongs
to $\mathcal{D}(v_{\mathrm{off}})$. -/
theorem dfrBackupSet_eq_univ_of_isRightPerfectMatching_erase {D : Digraph V}
    {S : Finset V} {v_off : V} {M₁ : (auxBipartiteGraph D (S.erase v_off)).Subgraph}
    (hperf : IsRightPerfectMatching D (S.erase v_off) M₁) :
    dfrBackupSet D S v_off = Finset.univ := by
  obtain ⟨hM₁, hcard⟩ := isRightPerfectMatching_iff_card.mp hperf
  have hmax : maxMatchingCard D (S.erase v_off) = Fintype.card V :=
    le_antisymm (maxMatchingCard_le_card D (S.erase v_off))
      (hcard ▸ le_maxMatchingCard hM₁)
  exact dfrBackupSet_eq_univ_of_maxMatchingCard_erase hmax

end BackupDefinitions

end Papers.arxiv_2104_01850
