module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nóra Gabriella Szőke, "Topological full
   groups of line-like minimal group actions are amenable", arXiv:2101.02042,
   https://arxiv.org/abs/2101.02042. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.BranchGroup.Grigorchuk
public import PaperLib.GroupTheory.GroupAction.BranchGroup.RegularBranch
public import PaperLib.GroupTheory.GroupAction.RootedTree.Boundary
public import Papers.arxiv_2101_02042.Preliminaries

/-!
# Grigorchuk Group Boundary Action and Line-Like Orbit

Formalization of properties of the First Grigorchuk group `TreeAut.Fin2.grigorchukGroup` acting
on the Cantor boundary `ℕ → Fin 2` supporting Corollary 1.2 (`Corollaries`) of Szőke,
*"Topological full groups of line-like minimal group actions are amenable"* (`arXiv:2101.02042v1`),
under standard Lean axioms:

- **Topology, level-transitivity, and minimality**: continuity of the `TreeAut X` action on
  `ℕ → X` for discrete `X` (`continuousConstSMul_treeAut_infWord`), inherited continuity for
  `grigorchukGroup` (`continuousConstSMul_grigorchukGroup_infWord`), level-transitivity
  (`isLevelTransitive_grigorchukGroup`), and minimality (`isMinimal_grigorchukGroup_infWord`).
- **Generators**: the symmetric generating finset `grigorchukGens = {1, a, b, c, d}`, symmetry
  (`inv_grigorchukGens_eq`), generation (`closure_grigorchukGens_eq_top`), and Schreier graph
  connectivity (`connected_leftSchreier_grigorchukGens`).
- **Reflected Gray code and exact `ℤ`-isometry on the `0^∞` orbit**: `grayCenter`,
  `grayIndexList`, `grayIndex` on eventually-zero words `evZeroWords`, identification of the
  `0^∞` orbit with `evZeroWords` (`orbit_zerosInfWord_eq_evZero`), and exact graph isometry
  `intQuasiIsometry_grayIndexOrbit` and `isQuasiIsometric_orbit_zerosInfWord_int`.
-/

public section

noncomputable section

open Set Function Filter
open scoped Topology Pointwise

namespace Papers.arxiv_2101_02042

/-! ### 1. Continuity, Level-Transitivity, and Minimality -/

section ContinuityAndMinimality

/-- The boundary action of `TreeAut X` on `ℕ → X` is continuous in the word variable whenever `X`
carries the discrete topology. -/
theorem continuousConstSMul_treeAut_infWord (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] : ContinuousConstSMul (TreeAut X) (ℕ → X) := by
  refine ⟨fun g ↦ continuous_pi_iff.mpr fun n ↦ continuous_iff_continuousAt.mpr fun w₀ ↦ ?_⟩
  let U : Set (ℕ → X) := ⋂ i : Fin (n + 1), (fun w : ℕ → X ↦ w i) ⁻¹' {w₀ i}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦ (isOpen_discrete {w₀ i.1}).preimage (continuous_apply i.1)
  have hw₀U : w₀ ∈ U := Set.mem_iInter.mpr fun _ ↦ Set.mem_singleton _
  refine (continuousAt_const (y := (g • w₀) n)).congr
    (Filter.eventually_of_mem (hU_open.mem_nhds hw₀U) fun w hw ↦ ?_)
  have hmem : ∀ i : Fin (n + 1), w i = w₀ i := fun i ↦
    Set.mem_singleton_iff.mp (Set.mem_iInter.mp hw i)
  have hpref : TreeAut.wordPrefix w n = TreeAut.wordPrefix w₀ n := by
    simp only [TreeAut.wordPrefix_def]
    exact List.ofFn_inj.mpr (funext fun i ↦ hmem ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
  have hn : w n = w₀ n := hmem ⟨n, Nat.lt_succ_self n⟩
  change (g • w₀) n = (g • w) n
  rw [TreeAut.smul_infWord_apply, TreeAut.smul_infWord_apply, hpref, hn]

/-- The action of the First Grigorchuk group on `ℕ → Fin 2` has continuous constant
left-multiplications. -/
theorem continuousConstSMul_grigorchukGroup_infWord :
    ContinuousConstSMul TreeAut.Fin2.grigorchukGroup (ℕ → Fin 2) := by
  have _ := continuousConstSMul_treeAut_infWord (Fin 2)
  exact ⟨fun g ↦ continuous_const_smul (g : TreeAut (Fin 2))⟩

/-- The First Grigorchuk group acts transitively on every level of the binary rooted tree. -/
theorem isLevelTransitive_grigorchukGroup :
    TreeAut.IsLevelTransitive TreeAut.Fin2.grigorchukGroup := by
  rcases TreeAut.Fin2.finite_or_isLevelTransitive_of_isSelfSimilar
      TreeAut.Fin2.isSelfSimilar_grigorchukGroup with hfin | hlt
  · exact absurd hfin (not_finite_iff_infinite.mpr TreeAut.Fin2.instInfiniteGrigorchukGroup)
  · exact hlt

private lemma isMinimal_infWord_of_isLevelTransitive {X : Type*} [TopologicalSpace X]
    {G : Subgroup (TreeAut X)} (hG : TreeAut.IsLevelTransitive G) :
    MulAction.IsMinimal G (ℕ → X) := by
  refine ⟨fun w ↦ dense_iff_inter_open.mpr fun U hUo ⟨v, hvU⟩ ↦ ?_⟩
  have hmem : U ∈ Filter.pi (fun i ↦ 𝓝 (v i)) := by rw [← nhds_pi]; exact hUo.mem_nhds hvU
  obtain ⟨I, hIfin, t, ht, hsub⟩ := Filter.mem_pi.mp hmem
  obtain ⟨Ifin, rfl⟩ := hIfin.exists_finset_coe
  let n : ℕ := Ifin.sup (fun i ↦ i + 1)
  have _ : MulAction.IsPretransitive G (List.Vector X n) :=
    TreeAut.actsTransitivelyOnLevel_iff.mp (hG n)
  let uw : List.Vector X n := ⟨TreeAut.wordPrefix w n, TreeAut.length_wordPrefix w n⟩
  let uv : List.Vector X n := ⟨TreeAut.wordPrefix v n, TreeAut.length_wordPrefix v n⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G uw uv
  change ((g : TreeAut X) • uw) = uv at hg
  have hlist : (g : TreeAut X) (TreeAut.wordPrefix w n) = TreeAut.wordPrefix v n :=
    (TreeAut.smul_vector_toList (g : TreeAut X) uw).symm.trans (congrArg List.Vector.toList hg)
  have hpref : TreeAut.wordPrefix (g • w) n = TreeAut.wordPrefix v n := by
    change TreeAut.wordPrefix ((g : TreeAut X) • w) n = TreeAut.wordPrefix v n
    rw [TreeAut.wordPrefix_smul, hlist]
  refine ⟨g • w, hsub fun i hi ↦ ?_, ⟨g, rfl⟩⟩
  have hin : i < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
    (Finset.le_sup (f := fun j ↦ j + 1) (Finset.mem_coe.mp hi))
  have hget : (TreeAut.wordPrefix (g • w) n)[i]'(by simpa [TreeAut.length_wordPrefix] using hin) =
      (TreeAut.wordPrefix v n)[i]'(by simpa [TreeAut.length_wordPrefix] using hin) := by
    simp only [hpref]
  rw [TreeAut.getElem_wordPrefix, TreeAut.getElem_wordPrefix] at hget
  rw [hget]
  exact mem_of_mem_nhds (ht i)

/-- The action of the First Grigorchuk group on the Cantor boundary `ℕ → Fin 2` is minimal. -/
theorem isMinimal_grigorchukGroup_infWord :
    MulAction.IsMinimal TreeAut.Fin2.grigorchukGroup (ℕ → Fin 2) :=
  isMinimal_infWord_of_isLevelTransitive isLevelTransitive_grigorchukGroup

end ContinuityAndMinimality

/-! ### 2. Generators of the First Grigorchuk Group -/

section GeneratorsAndSchreier

/-- Generator `a` viewed in `TreeAut.Fin2.grigorchukGroup`. -/
def grigorchukGenA : TreeAut.Fin2.grigorchukGroup :=
  ⟨TreeAut.Fin2.grigorchukA, TreeAut.Fin2.grigorchukA_mem_grigorchukGroup⟩

/-- Generator `b` viewed in `TreeAut.Fin2.grigorchukGroup`. -/
def grigorchukGenB : TreeAut.Fin2.grigorchukGroup :=
  ⟨TreeAut.Fin2.grigorchukB, TreeAut.Fin2.grigorchukB_mem_grigorchukGroup⟩

/-- Generator `c` viewed in `TreeAut.Fin2.grigorchukGroup`. -/
def grigorchukGenC : TreeAut.Fin2.grigorchukGroup :=
  ⟨TreeAut.Fin2.grigorchukC, TreeAut.Fin2.grigorchukC_mem_grigorchukGroup⟩

/-- Generator `d` viewed in `TreeAut.Fin2.grigorchukGroup`. -/
def grigorchukGenD : TreeAut.Fin2.grigorchukGroup :=
  ⟨TreeAut.Fin2.grigorchukD, TreeAut.Fin2.grigorchukD_mem_grigorchukGroup⟩

/-- Coercion of `grigorchukGenA` to `TreeAut (Fin 2)`. -/
@[simp, grind =]
theorem coe_grigorchukGenA :
    (grigorchukGenA : TreeAut (Fin 2)) = TreeAut.Fin2.grigorchukA := by rfl

/-- Coercion of `grigorchukGenB` to `TreeAut (Fin 2)`. -/
@[simp, grind =]
theorem coe_grigorchukGenB :
    (grigorchukGenB : TreeAut (Fin 2)) = TreeAut.Fin2.grigorchukB := by rfl

/-- Coercion of `grigorchukGenC` to `TreeAut (Fin 2)`. -/
@[simp, grind =]
theorem coe_grigorchukGenC :
    (grigorchukGenC : TreeAut (Fin 2)) = TreeAut.Fin2.grigorchukC := by rfl

/-- Coercion of `grigorchukGenD` to `TreeAut (Fin 2)`. -/
@[simp, grind =]
theorem coe_grigorchukGenD :
    (grigorchukGenD : TreeAut (Fin 2)) = TreeAut.Fin2.grigorchukD := by rfl

/-- Finite symmetric generating set `{1, a, b, c, d}` of the First Grigorchuk group. -/
def grigorchukGens : Finset TreeAut.Fin2.grigorchukGroup :=
  let _ := Classical.typeDecidableEq TreeAut.Fin2.grigorchukGroup
  {1, grigorchukGenA, grigorchukGenB, grigorchukGenC, grigorchukGenD}

/-- Definitional unfolding of `grigorchukGens`. -/
theorem grigorchukGens_def :
    grigorchukGens =
      let _ := Classical.typeDecidableEq TreeAut.Fin2.grigorchukGroup
      ({1, grigorchukGenA, grigorchukGenB, grigorchukGenC, grigorchukGenD} :
        Finset TreeAut.Fin2.grigorchukGroup) := by rfl

/-- Membership characterization for `grigorchukGens`. -/
@[simp, grind =]
theorem mem_grigorchukGens_iff {g : TreeAut.Fin2.grigorchukGroup} :
    g ∈ grigorchukGens ↔ g = 1 ∨ g = grigorchukGenA ∨ g = grigorchukGenB ∨
      g = grigorchukGenC ∨ g = grigorchukGenD := by
  let _ := Classical.typeDecidableEq TreeAut.Fin2.grigorchukGroup
  rw [grigorchukGens_def]
  simp

/-- Coercion of `grigorchukGens` to `Set TreeAut.Fin2.grigorchukGroup`. -/
theorem coe_grigorchukGens :
    (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup) =
      {1, grigorchukGenA, grigorchukGenB, grigorchukGenC, grigorchukGenD} := by
  ext g; simp

/-- The identity belongs to `grigorchukGens`. -/
theorem one_mem_grigorchukGens : (1 : TreeAut.Fin2.grigorchukGroup) ∈ grigorchukGens := by simp

/-- Generator `a` belongs to `grigorchukGens`. -/
theorem grigorchukGenA_mem_grigorchukGens : grigorchukGenA ∈ grigorchukGens := by simp

/-- Generator `b` belongs to `grigorchukGens`. -/
theorem grigorchukGenB_mem_grigorchukGens : grigorchukGenB ∈ grigorchukGens := by simp

/-- Generator `c` belongs to `grigorchukGens`. -/
theorem grigorchukGenC_mem_grigorchukGens : grigorchukGenC ∈ grigorchukGens := by simp

/-- Generator `d` belongs to `grigorchukGens`. -/
theorem grigorchukGenD_mem_grigorchukGens : grigorchukGenD ∈ grigorchukGens := by simp

/-- The generating set `grigorchukGens` is symmetric (`S⁻¹ = S`). -/
theorem inv_grigorchukGens_eq :
    ((grigorchukGens : Set TreeAut.Fin2.grigorchukGroup))⁻¹ =
      (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup) := by
  have hinv_eq : ∀ x : TreeAut.Fin2.grigorchukGroup,
      x ∈ grigorchukGens → x⁻¹ ∈ grigorchukGens := by
    intro x hx
    rcases mem_grigorchukGens_iff.mp hx with rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [show grigorchukGenA⁻¹ = grigorchukGenA from Subtype.ext TreeAut.Fin2.grigorchukA_inv]
      exact grigorchukGenA_mem_grigorchukGens
    · rw [show grigorchukGenB⁻¹ = grigorchukGenB from Subtype.ext TreeAut.Fin2.grigorchukB_inv]
      exact grigorchukGenB_mem_grigorchukGens
    · rw [show grigorchukGenC⁻¹ = grigorchukGenC from Subtype.ext TreeAut.Fin2.grigorchukC_inv]
      exact grigorchukGenC_mem_grigorchukGens
    · rw [show grigorchukGenD⁻¹ = grigorchukGenD from Subtype.ext TreeAut.Fin2.grigorchukD_inv]
      exact grigorchukGenD_mem_grigorchukGens
  ext g
  exact ⟨fun hg ↦ by rw [← inv_inv g]; exact hinv_eq g⁻¹ hg, fun hg ↦ hinv_eq g hg⟩

/-- `grigorchukGens` generates the entire First Grigorchuk group. -/
theorem closure_grigorchukGens_eq_top :
    Subgroup.closure (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup) = ⊤ := by
  refine eq_top_iff.mpr fun ⟨g, hg⟩ _ ↦ ?_
  have hg' : g ∈ Subgroup.closure
      ({TreeAut.Fin2.grigorchukA, TreeAut.Fin2.grigorchukB,
        TreeAut.Fin2.grigorchukC, TreeAut.Fin2.grigorchukD} : Set (TreeAut (Fin 2))) := by
    rwa [← TreeAut.Fin2.grigorchukGroup_def]
  refine Subgroup.closure_induction
    (p := fun x _ ↦ ∀ h : x ∈ TreeAut.Fin2.grigorchukGroup,
      (⟨x, h⟩ : TreeAut.Fin2.grigorchukGroup) ∈
        Subgroup.closure (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup))
    (fun x hx _ ↦ ?_) (fun _ ↦ Subgroup.one_mem _)
    (fun x y hx hy ihx ihy _ ↦ ?_) (fun x hx ihx _ ↦ ?_) hg' hg
  · rcases hx with rfl | rfl | rfl | rfl
    · exact Subgroup.subset_closure grigorchukGenA_mem_grigorchukGens
    · exact Subgroup.subset_closure grigorchukGenB_mem_grigorchukGens
    · exact Subgroup.subset_closure grigorchukGenC_mem_grigorchukGens
    · exact Subgroup.subset_closure grigorchukGenD_mem_grigorchukGens
  · have hx' : x ∈ TreeAut.Fin2.grigorchukGroup := by
      rw [TreeAut.Fin2.grigorchukGroup_def]; exact hx
    have hy' : y ∈ TreeAut.Fin2.grigorchukGroup := by
      rw [TreeAut.Fin2.grigorchukGroup_def]; exact hy
    exact Subgroup.mul_mem _ (ihx hx') (ihy hy')
  · have hx' : x ∈ TreeAut.Fin2.grigorchukGroup := by
      rw [TreeAut.Fin2.grigorchukGroup_def]; exact hx
    exact Subgroup.inv_mem _ (ihx hx')

/-- The left Schreier graph of `grigorchukGroup` on any orbit with respect to `grigorchukGens` is
connected. -/
theorem connected_leftSchreier_grigorchukGens (w₀ : ℕ → Fin 2) :
    (SimpleGraph.leftSchreier TreeAut.Fin2.grigorchukGroup
      (X := MulAction.orbit TreeAut.Fin2.grigorchukGroup w₀)
      (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup)).Connected :=
  schreierOrbitConnected closure_grigorchukGens_eq_top w₀

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

end GeneratorsAndSchreier

/-! ### 3. Reflected Gray Code and Exact `ℤ`-Isometry on the `0^∞` Orbit -/

section ZerosOrbitAndGrayCode

/-- Constant all-zeros infinite binary word $0^\infty : \mathbb{N} \to \mathrm{Fin}\,2$. -/
def zerosInfWord : ℕ → Fin 2 := fun _ ↦ 0

/-- Definitional unfolding of `zerosInfWord`. -/
theorem zerosInfWord_def : zerosInfWord = fun _ : ℕ ↦ (0 : Fin 2) := by rfl

/-- Evaluation of `zerosInfWord`. -/
@[simp, grind =]
theorem zerosInfWord_apply (n : ℕ) : zerosInfWord n = 0 := by rfl

/-- Reflection centers $C(0) = -1$, $C(k + 1) = -1 - 2 C(k)$ defining the reflected Gray code on
eventually-zero binary sequences. -/
def grayCenter : ℕ → ℤ
  | 0 => -1
  | k + 1 => -1 - 2 * grayCenter k

/-- Base value `grayCenter 0 = -1`. -/
@[simp]
theorem grayCenter_zero : grayCenter 0 = -1 := by rfl

/-- Recurrence `grayCenter (k + 1) = -1 - 2 * grayCenter k`. -/
@[simp]
theorem grayCenter_succ (k : ℕ) : grayCenter (k + 1) = -1 - 2 * grayCenter k := by rfl

/-- Parity of the number of `1`-bits in a finite binary word, valued in `{0, 1} ⊆ ℤ`. -/
def grayParity : List (Fin 2) → ℤ
  | [] => 0
  | x :: r => if x = 1 then 1 - grayParity r else grayParity r

/-- `grayParity [] = 0`. -/
@[simp]
theorem grayParity_nil : grayParity [] = 0 := by rfl

/-- `grayParity (0 :: r) = grayParity r`. -/
@[simp]
theorem grayParity_cons_zero (r : List (Fin 2)) : grayParity (0 :: r) = grayParity r := by
  simp [grayParity]

/-- `grayParity (1 :: r) = 1 - grayParity r`. -/
@[simp]
theorem grayParity_cons_one (r : List (Fin 2)) : grayParity (1 :: r) = 1 - grayParity r := by
  simp [grayParity]

/-- `grayParity` always takes value `0` or `1`. -/
theorem grayParity_zero_or_one (r : List (Fin 2)) : grayParity r = 0 ∨ grayParity r = 1 := by
  induction r with
  | nil => exact Or.inl rfl
  | cons x r ih =>
    rcases fin2_eq_zero_or_one x with rfl | rfl <;> rcases ih with h | h <;> simp [h]

private def grayIndexListAux : ℕ → ℤ → List (Fin 2) → ℤ
  | _, acc, [] => acc
  | k, acc, x :: r => grayIndexListAux (k + 1) (if x = 1 then grayCenter k - acc else acc) r

/-- Reflected Gray-code integer index of a finite binary prefix. -/
def grayIndexList (l : List (Fin 2)) : ℤ :=
  grayIndexListAux 0 0 l

/-- `grayIndexList [] = 0`. -/
@[simp]
theorem grayIndexList_nil : grayIndexList [] = 0 := by rfl

private lemma grayIndexListAux_recurrence (k : ℕ) (acc : ℤ) (r : List (Fin 2)) :
    grayIndexListAux (k + 1) (-2 * acc) r = -2 * grayIndexListAux k acc r - grayParity r ∧
    grayIndexListAux (k + 1) (-1 - 2 * acc) r =
      -2 * grayIndexListAux k acc r - (1 - grayParity r) := by
  induction r generalizing k acc with
  | nil => simp only [grayIndexListAux, grayParity_nil]; omega
  | cons x r ih =>
    rcases fin2_eq_zero_or_one x with rfl | rfl
    · simp only [grayIndexListAux, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
        grayParity_cons_zero]
      exact ih (k + 1) acc
    · simp only [grayIndexListAux, ↓reduceIte, grayParity_cons_one, grayCenter_succ]
      have h1 : -1 - 2 * grayCenter k - (-2 * acc) = -1 - 2 * (grayCenter k - acc) := by ring
      have h2 : -1 - 2 * grayCenter k - (-1 - 2 * acc) = -2 * (grayCenter k - acc) := by ring
      have hih := ih (k + 1) (grayCenter k - acc)
      rw [h1, h2]
      exact ⟨hih.2, by simpa using hih.1⟩

/-- Prepending `0` shifts `grayIndexList` via `r ↦ -2 * z(r) - parity(r)`. -/
theorem grayIndexList_cons_zero (r : List (Fin 2)) :
    grayIndexList (0 :: r) = -2 * grayIndexList r - grayParity r := by
  simpa [grayIndexList, grayIndexListAux] using (grayIndexListAux_recurrence 0 0 r).1

/-- Prepending `1` shifts `grayIndexList` via `r ↦ -2 * z(r) - (1 - parity(r))`. -/
theorem grayIndexList_cons_one (r : List (Fin 2)) :
    grayIndexList (1 :: r) = -2 * grayIndexList r - (1 - grayParity r) := by
  simpa [grayIndexList, grayIndexListAux] using (grayIndexListAux_recurrence 0 0 r).2

/-- The parity of `grayIndexList r` modulo `2` equals `grayParity r`. -/
theorem grayIndexList_mod_two (r : List (Fin 2)) : grayIndexList r % 2 = grayParity r := by
  induction r with
  | nil => simp
  | cons x r _ =>
    rcases fin2_eq_zero_or_one x with rfl | rfl
    · rw [grayIndexList_cons_zero, grayParity_cons_zero]
      rcases grayParity_zero_or_one r with h | h <;> omega
    · rw [grayIndexList_cons_one, grayParity_cons_one]
      rcases grayParity_zero_or_one r with h | h <;> omega

private lemma grayIndexListAux_append_zero (k : ℕ) (acc : ℤ) (l : List (Fin 2)) :
    grayIndexListAux k acc (l ++ [0]) = grayIndexListAux k acc l := by
  induction l generalizing k acc with
  | nil => simp [grayIndexListAux]
  | cons x r ih => rcases fin2_eq_zero_or_one x with rfl | rfl <;> simp [grayIndexListAux, ih]

private lemma grayParity_append_zero (l : List (Fin 2)) :
    grayParity (l ++ [0]) = grayParity l := by
  induction l with
  | nil => simp
  | cons x r ih => rcases fin2_eq_zero_or_one x with rfl | rfl <;> simp [ih]

/-- Appending trailing zeros does not change `grayIndexList`. -/
@[simp]
theorem grayIndexList_append_replicate_zero (l : List (Fin 2)) (m : ℕ) :
    grayIndexList (l ++ List.replicate m 0) = grayIndexList l := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc, grayIndexList, grayIndexListAux_append_zero]
    exact ih

/-- Appending trailing zeros does not change `grayParity`. -/
@[simp]
theorem grayParity_append_replicate_zero (l : List (Fin 2)) (m : ℕ) :
    grayParity (l ++ List.replicate m 0) = grayParity l := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ', ← List.append_assoc, grayParity_append_zero]; exact ih

/-- `grayIndexList` is injective on binary words of any fixed length. -/
theorem grayIndexList_injective_of_length_eq {u v : List (Fin 2)} (hlen : u.length = v.length)
    (hval : grayIndexList u = grayIndexList v) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => simp at hlen
  | cons x u ih =>
    cases v with
    | nil => simp at hlen
    | cons y v =>
      have hp₁ := grayParity_zero_or_one u
      have hp₂ := grayParity_zero_or_one v
      have hm₁ := grayIndexList_mod_two u
      have hm₂ := grayIndexList_mod_two v
      rcases fin2_eq_zero_or_one x with rfl | rfl <;> rcases fin2_eq_zero_or_one y with rfl | rfl
      · rw [grayIndexList_cons_zero, grayIndexList_cons_zero] at hval
        rw [ih (by simpa using hlen) (by omega)]
      · rw [grayIndexList_cons_zero, grayIndexList_cons_one] at hval; omega
      · rw [grayIndexList_cons_one, grayIndexList_cons_zero] at hval; omega
      · rw [grayIndexList_cons_one, grayIndexList_cons_one] at hval
        rw [ih (by simpa using hlen) (by omega)]

private def grayBounds : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | n + 1 => (-2 * (grayBounds n).2 - 1, -2 * (grayBounds n).1)

private lemma grayBounds_two_mul (k : ℕ) :
    (grayBounds (2 * k)).1 ≤ -(k : ℤ) ∧ (k : ℤ) ≤ (grayBounds (2 * k)).2 := by
  induction k with
  | zero => simp [grayBounds]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp only [grayBounds]
    omega

private lemma exists_grayIndexList_eq_of_mem_bounds (n : ℕ) (z : ℤ)
    (hlo : (grayBounds n).1 ≤ z) (hhi : z ≤ (grayBounds n).2) :
    ∃ l : List (Fin 2), l.length = n ∧ grayIndexList l = z := by
  induction n generalizing z with
  | zero =>
    simp only [grayBounds] at hlo hhi
    exact ⟨[], rfl, by rw [show z = 0 by omega, grayIndexList_nil]⟩
  | succ n ih =>
    simp only [grayBounds] at hlo hhi
    by_cases hz : z % 2 = 0
    · obtain ⟨r, hrlen, hrval⟩ := ih (-(z / 2)) (by omega) (by omega)
      rcases grayParity_zero_or_one r with hp | hp
      · exact ⟨0 :: r, by simpa using hrlen, by rw [grayIndexList_cons_zero, hrval, hp]; omega⟩
      · exact ⟨1 :: r, by simpa using hrlen, by rw [grayIndexList_cons_one, hrval, hp]; omega⟩
    · obtain ⟨r, hrlen, hrval⟩ := ih (-((z + 1) / 2)) (by omega) (by omega)
      rcases grayParity_zero_or_one r with hp | hp
      · exact ⟨1 :: r, by simpa using hrlen, by rw [grayIndexList_cons_one, hrval, hp]; omega⟩
      · exact ⟨0 :: r, by simpa using hrlen, by rw [grayIndexList_cons_zero, hrval, hp]; omega⟩

/-- Every integer `z : ℤ` is realized as `grayIndexList l` for some finite binary list `l`. -/
theorem exists_grayIndexList_eq (z : ℤ) : ∃ l : List (Fin 2), grayIndexList l = z := by
  let k := z.natAbs
  have hb := grayBounds_two_mul k
  obtain ⟨l, _, hl⟩ := exists_grayIndexList_eq_of_mem_bounds (2 * k) z
    (hb.1.trans (by omega)) ((by omega : z ≤ (k : ℤ)).trans hb.2)
  exact ⟨l, hl⟩

/-- Set of eventually-zero infinite binary words. -/
def evZeroWords : Set (ℕ → Fin 2) :=
  {w : ℕ → Fin 2 | ∃ N : ℕ, ∀ n ≥ N, w n = 0}

/-- Definitional unfolding of `evZeroWords`. -/
theorem evZeroWords_def : evZeroWords = {w : ℕ → Fin 2 | ∃ N : ℕ, ∀ n ≥ N, w n = 0} := by rfl

/-- Membership characterization for `evZeroWords`. -/
@[simp, grind =]
theorem mem_evZeroWords_iff {w : ℕ → Fin 2} :
    w ∈ evZeroWords ↔ ∃ N : ℕ, ∀ n ≥ N, w n = 0 := by rfl

/-- The all-zeros word belongs to `evZeroWords`. -/
theorem zerosInfWord_mem_evZeroWords : zerosInfWord ∈ evZeroWords := ⟨0, fun _ _ ↦ rfl⟩

/-- Parity of the number of `1`-bits in an eventually-zero word, valued in `{0, 1} ⊆ ℤ`. -/
def wordParity (w : evZeroWords) : ℤ :=
  let _ := Classical.decPred fun N : ℕ ↦ ∀ n ≥ N, w.1 n = 0
  grayParity (TreeAut.wordPrefix w.1 (Nat.find w.2))

/-- Reflected Gray-code index $z(w) \in \mathbb{Z}$ of an eventually-zero word $w$. -/
def grayIndex (w : evZeroWords) : ℤ :=
  let _ := Classical.decPred fun N : ℕ ↦ ∀ n ≥ N, w.1 n = 0
  grayIndexList (TreeAut.wordPrefix w.1 (Nat.find w.2))

private lemma wordPrefix_add_zero_tail {w : ℕ → Fin 2} {N₁ N₂ : ℕ} (hN₁ : ∀ n ≥ N₁, w n = 0)
    (hle : N₁ ≤ N₂) :
    TreeAut.wordPrefix w N₂ = TreeAut.wordPrefix w N₁ ++ List.replicate (N₂ - N₁) 0 := by
  have hadd : N₁ + (N₂ - N₁) = N₂ := Nat.add_sub_cancel' hle
  rw [← hadd, TreeAut.wordPrefix_add, hadd]
  congr 1
  refine List.ext_getElem (by simp [TreeAut.length_wordPrefix]) fun i hi₁ _ ↦ ?_
  rw [TreeAut.getElem_wordPrefix _ _ _ hi₁, TreeAut.wordDrop_apply, List.getElem_replicate]
  exact hN₁ (N₁ + i) (Nat.le_add_right N₁ i)

/-- `wordParity` agrees with `grayParity` on any sufficiently long prefix covering the tail. -/
theorem wordParity_eq_grayParity {w : evZeroWords} {N : ℕ} (hN : ∀ n ≥ N, w.1 n = 0) :
    wordParity w = grayParity (TreeAut.wordPrefix w.1 N) := by
  classical
  let M : ℕ := Nat.find w.2
  have hM : ∀ n ≥ M, w.1 n = 0 := Nat.find_spec w.2
  change grayParity (TreeAut.wordPrefix w.1 M) = grayParity (TreeAut.wordPrefix w.1 N)
  rcases le_total M N with hMN | hNM
  · rw [wordPrefix_add_zero_tail hM hMN, grayParity_append_replicate_zero]
  · rw [wordPrefix_add_zero_tail hN hNM, grayParity_append_replicate_zero]

/-- `grayIndex` agrees with `grayIndexList` on any sufficiently long prefix covering the tail. -/
theorem grayIndex_eq_grayIndexList {w : evZeroWords} {N : ℕ} (hN : ∀ n ≥ N, w.1 n = 0) :
    grayIndex w = grayIndexList (TreeAut.wordPrefix w.1 N) := by
  classical
  let M : ℕ := Nat.find w.2
  have hM : ∀ n ≥ M, w.1 n = 0 := Nat.find_spec w.2
  change grayIndexList (TreeAut.wordPrefix w.1 M) = grayIndexList (TreeAut.wordPrefix w.1 N)
  rcases le_total M N with hMN | hNM
  · rw [wordPrefix_add_zero_tail hM hMN, grayIndexList_append_replicate_zero]
  · rw [wordPrefix_add_zero_tail hN hNM, grayIndexList_append_replicate_zero]

/-- `grayIndex` at `zerosInfWord` equals `0`. -/
@[simp]
theorem grayIndex_zerosInfWord :
    grayIndex ⟨zerosInfWord, zerosInfWord_mem_evZeroWords⟩ = 0 := by
  rw [grayIndex_eq_grayIndexList (N := 0) (fun _ _ ↦ rfl), TreeAut.wordPrefix_zero,
    grayIndexList_nil]

/-- `wordParity` at `zerosInfWord` equals `0`. -/
@[simp]
theorem wordParity_zerosInfWord :
    wordParity ⟨zerosInfWord, zerosInfWord_mem_evZeroWords⟩ = 0 := by
  rw [wordParity_eq_grayParity (N := 0) (fun _ _ ↦ rfl), TreeAut.wordPrefix_zero, grayParity_nil]

/-- `wordParity` always takes value `0` or `1`. -/
theorem wordParity_zero_or_one (w : evZeroWords) : wordParity w = 0 ∨ wordParity w = 1 :=
  grayParity_zero_or_one _

/-- `grayIndex` is injective on `evZeroWords`. -/
theorem grayIndex_injective : Function.Injective grayIndex := by
  classical
  intro w₁ w₂ h
  let N := max (Nat.find w₁.2) (Nat.find w₂.2)
  have h₁ : ∀ n ≥ N, w₁.1 n = 0 := fun n hn ↦
    Nat.find_spec w₁.2 n (le_trans (le_max_left _ _) hn)
  have h₂ : ∀ n ≥ N, w₂.1 n = 0 := fun n hn ↦
    Nat.find_spec w₂.2 n (le_trans (le_max_right _ _) hn)
  rw [grayIndex_eq_grayIndexList h₁, grayIndex_eq_grayIndexList h₂] at h
  have hpref := grayIndexList_injective_of_length_eq (by simp [TreeAut.length_wordPrefix]) h
  ext1
  refine funext fun n ↦ ?_
  by_cases hn : n < N
  · have hn₁ : n < (TreeAut.wordPrefix w₁.1 N).length := by
      rw [TreeAut.length_wordPrefix]; exact hn
    have hn₂ : n < (TreeAut.wordPrefix w₂.1 N).length := by
      rw [TreeAut.length_wordPrefix]; exact hn
    rw [← TreeAut.getElem_wordPrefix w₁.1 N n hn₁, ← TreeAut.getElem_wordPrefix w₂.1 N n hn₂]
    simp [hpref]
  · have hge : N ≤ n := Nat.le_of_not_lt hn
    rw [h₁ n hge, h₂ n hge]

private def evParity (w : ℕ → Fin 2) : ℤ :=
  let _ := Classical.propDecidable (w ∈ evZeroWords)
  if hw : w ∈ evZeroWords then wordParity ⟨w, hw⟩ else 0

private def evIndex (w : ℕ → Fin 2) : ℤ :=
  let _ := Classical.propDecidable (w ∈ evZeroWords)
  if hw : w ∈ evZeroWords then grayIndex ⟨w, hw⟩ else 0

private lemma evParity_eq {w : ℕ → Fin 2} (hw : w ∈ evZeroWords) :
    evParity w = wordParity ⟨w, hw⟩ := by
  let _ := Classical.propDecidable (w ∈ evZeroWords)
  simp [evParity, hw]

private lemma evIndex_eq {w : ℕ → Fin 2} (hw : w ∈ evZeroWords) :
    evIndex w = grayIndex ⟨w, hw⟩ := by
  let _ := Classical.propDecidable (w ∈ evZeroWords)
  simp [evIndex, hw]

private lemma evParity_zero_or_one {w : ℕ → Fin 2} (hw : w ∈ evZeroWords) :
    evParity w = 0 ∨ evParity w = 1 := by
  rw [evParity_eq hw]; exact wordParity_zero_or_one _

private lemma prependWord_singleton_mem_evZeroWords (x : Fin 2) {w : ℕ → Fin 2}
    (hw : w ∈ evZeroWords) : TreeAut.prependWord [x] w ∈ evZeroWords := by
  obtain ⟨N, hN⟩ := hw
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  rw [TreeAut.prependWord_of_le (by simp; omega)]
  exact hN (n - 1) (by omega)

private lemma wordDrop_one_mem_evZeroWords {w : ℕ → Fin 2} (hw : w ∈ evZeroWords) :
    TreeAut.wordDrop w 1 ∈ evZeroWords := by
  obtain ⟨N, hN⟩ := hw
  exact ⟨N, fun n hn ↦ hN (1 + n) (by omega)⟩

private lemma wordPrefix_prependWord_singleton (x : Fin 2) (w : ℕ → Fin 2) (N : ℕ) :
    TreeAut.wordPrefix (TreeAut.prependWord [x] w) (N + 1) = x :: TreeAut.wordPrefix w N := by
  have hd : TreeAut.wordDrop (TreeAut.prependWord [x] w) 1 = w := by
    simpa using TreeAut.wordDrop_prependWord_self [x] w
  have h1 : TreeAut.wordPrefix (TreeAut.prependWord [x] w) 1 = [x] := by
    rw [TreeAut.wordPrefix_succ, TreeAut.wordPrefix_zero, TreeAut.prependWord_cons_zero]; rfl
  rw [Nat.add_comm N 1, TreeAut.wordPrefix_add, hd, h1, List.singleton_append]

private lemma evParity_prependWord_zero {w : ℕ → Fin 2} (hw : w ∈ evZeroWords) :
    evParity (TreeAut.prependWord [0] w) = evParity w := by
  obtain ⟨N, hN⟩ := mem_evZeroWords_iff.mp hw
  have hN1 : ∀ n ≥ N + 1, TreeAut.prependWord [0] w n = 0 := fun n hn ↦ by
    rw [TreeAut.prependWord_of_le (by simp; omega)]; exact hN (n - 1) (by omega)
  rw [evParity_eq ⟨N + 1, hN1⟩, wordParity_eq_grayParity hN1,
    wordPrefix_prependWord_singleton, grayParity_cons_zero,
    ← wordParity_eq_grayParity (w := ⟨w, hw⟩) hN, ← evParity_eq hw]

private lemma evParity_prependWord_one {w : ℕ → Fin 2} (hw : w ∈ evZeroWords) :
    evParity (TreeAut.prependWord [1] w) = 1 - evParity w := by
  obtain ⟨N, hN⟩ := mem_evZeroWords_iff.mp hw
  have hN1 : ∀ n ≥ N + 1, TreeAut.prependWord [1] w n = 0 := fun n hn ↦ by
    rw [TreeAut.prependWord_of_le (by simp; omega)]; exact hN (n - 1) (by omega)
  rw [evParity_eq ⟨N + 1, hN1⟩, wordParity_eq_grayParity hN1,
    wordPrefix_prependWord_singleton, grayParity_cons_one,
    ← wordParity_eq_grayParity (w := ⟨w, hw⟩) hN, ← evParity_eq hw]

private lemma evIndex_prependWord_zero {w : ℕ → Fin 2} (hw : w ∈ evZeroWords) :
    evIndex (TreeAut.prependWord [0] w) = -2 * evIndex w - evParity w := by
  obtain ⟨N, hN⟩ := mem_evZeroWords_iff.mp hw
  have hN1 : ∀ n ≥ N + 1, TreeAut.prependWord [0] w n = 0 := fun n hn ↦ by
    rw [TreeAut.prependWord_of_le (by simp; omega)]; exact hN (n - 1) (by omega)
  rw [evIndex_eq ⟨N + 1, hN1⟩, grayIndex_eq_grayIndexList hN1,
    wordPrefix_prependWord_singleton, grayIndexList_cons_zero,
    ← grayIndex_eq_grayIndexList (w := ⟨w, hw⟩) hN,
    ← wordParity_eq_grayParity (w := ⟨w, hw⟩) hN, ← evIndex_eq hw, ← evParity_eq hw]

private lemma evIndex_prependWord_one {w : ℕ → Fin 2} (hw : w ∈ evZeroWords) :
    evIndex (TreeAut.prependWord [1] w) = -2 * evIndex w - (1 - evParity w) := by
  obtain ⟨N, hN⟩ := mem_evZeroWords_iff.mp hw
  have hN1 : ∀ n ≥ N + 1, TreeAut.prependWord [1] w n = 0 := fun n hn ↦ by
    rw [TreeAut.prependWord_of_le (by simp; omega)]; exact hN (n - 1) (by omega)
  rw [evIndex_eq ⟨N + 1, hN1⟩, grayIndex_eq_grayIndexList hN1,
    wordPrefix_prependWord_singleton, grayIndexList_cons_one,
    ← grayIndex_eq_grayIndexList (w := ⟨w, hw⟩) hN,
    ← wordParity_eq_grayParity (w := ⟨w, hw⟩) hN, ← evIndex_eq hw, ← evParity_eq hw]

private lemma prependWord_head_tail (w : ℕ → Fin 2) :
    TreeAut.prependWord [w 0] (TreeAut.wordDrop w 1) = w := by
  have h1 : TreeAut.wordPrefix w 1 = [w 0] := by
    rw [TreeAut.wordPrefix_succ, TreeAut.wordPrefix_zero]; rfl
  rw [← h1]
  exact TreeAut.prependWord_wordPrefix_wordDrop w 1

private lemma grigorchukA_smul_eq (w : ℕ → Fin 2) :
    TreeAut.Fin2.grigorchukA • w =
      TreeAut.prependWord [Equiv.swap (0 : Fin 2) 1 (w 0)] (TreeAut.wordDrop w 1) := by
  conv_lhs => rw [← prependWord_head_tail w]
  rw [TreeAut.smul_prependWord, TreeAut.apply_singleton, TreeAut.Fin2.firstLevelPerm_grigorchukA,
    TreeAut.restrict_singleton, TreeAut.Fin2.restrictLetter_grigorchukA, one_smul]

private lemma grigorchukA_step {w : ℕ → Fin 2} (hw : w ∈ evZeroWords) :
    TreeAut.Fin2.grigorchukA • w ∈ evZeroWords ∧
      evParity (TreeAut.Fin2.grigorchukA • w) = 1 - evParity w ∧
      evIndex (TreeAut.Fin2.grigorchukA • w) - evIndex w = 2 * evParity w - 1 := by
  have hr := wordDrop_one_mem_evZeroWords hw
  have ha : TreeAut.Fin2.grigorchukA • w ∈ evZeroWords := by
    rw [grigorchukA_smul_eq]; exact prependWord_singleton_mem_evZeroWords _ hr
  refine ⟨ha, ?_⟩
  rcases fin2_eq_zero_or_one (w 0) with h0 | h0
  · have hp0 : evParity w = evParity (TreeAut.wordDrop w 1) := by
      conv_lhs => rw [← prependWord_head_tail w, h0]
      exact evParity_prependWord_zero hr
    have hz0 : evIndex w =
        -2 * evIndex (TreeAut.wordDrop w 1) - evParity (TreeAut.wordDrop w 1) := by
      conv_lhs => rw [← prependWord_head_tail w, h0]
      exact evIndex_prependWord_zero hr
    have ha0 : TreeAut.Fin2.grigorchukA • w =
        TreeAut.prependWord [1] (TreeAut.wordDrop w 1) := by
      rw [grigorchukA_smul_eq, h0]; rfl
    rw [ha0, evParity_prependWord_one hr, evIndex_prependWord_one hr, hp0, hz0]
    exact ⟨rfl, by ring⟩
  · have hp1 : evParity w = 1 - evParity (TreeAut.wordDrop w 1) := by
      conv_lhs => rw [← prependWord_head_tail w, h0]
      exact evParity_prependWord_one hr
    have hz1 : evIndex w =
        -2 * evIndex (TreeAut.wordDrop w 1) - (1 - evParity (TreeAut.wordDrop w 1)) := by
      conv_lhs => rw [← prependWord_head_tail w, h0]
      exact evIndex_prependWord_one hr
    have ha1 : TreeAut.Fin2.grigorchukA • w =
        TreeAut.prependWord [0] (TreeAut.wordDrop w 1) := by
      rw [grigorchukA_smul_eq, h0]; rfl
    rw [ha1, evParity_prependWord_zero hr, evIndex_prependWord_zero hr, hp1, hz1]
    exact ⟨by ring, by ring⟩

private def IsGoodBCDShift (s : TreeAut (Fin 2)) (w : ℕ → Fin 2) : Prop :=
  s • w ∈ evZeroWords ∧
    evParity (s • w) = 1 - evParity w ∧
    evIndex (s • w) - evIndex w = 1 - 2 * evParity w

private lemma isGoodBCDShift_prependOne {s s' : TreeAut (Fin 2)} {r : ℕ → Fin 2}
    (hr : r ∈ evZeroWords)
    (hstep : s' • TreeAut.prependWord [1] r = TreeAut.prependWord [1] (s • r))
    (hs : IsGoodBCDShift s r) :
    IsGoodBCDShift s' (TreeAut.prependWord [1] r) := by
  rcases hs with ⟨hsr, hp, hz⟩
  refine ⟨by rw [hstep]; exact prependWord_singleton_mem_evZeroWords 1 hsr, ?_, ?_⟩
  · rw [hstep, evParity_prependWord_one hsr, hp, evParity_prependWord_one hr]
  · rw [hstep, evIndex_prependWord_one hsr, evIndex_prependWord_one hr, hp,
      evParity_prependWord_one hr]
    linarith [hz]

private lemma bcd_step_head_zero {w : ℕ → Fin 2} (hw : w ∈ evZeroWords) (h0 : w 0 = 0) :
    TreeAut.Fin2.grigorchukD • w = w ∧
      IsGoodBCDShift TreeAut.Fin2.grigorchukB w ∧
      IsGoodBCDShift TreeAut.Fin2.grigorchukC w := by
  have hr := wordDrop_one_mem_evZeroWords hw
  have hw' : w = TreeAut.prependWord [0] (TreeAut.wordDrop w 1) := by
    conv_rhs => rw [← h0, prependWord_head_tail w]
  have hbw : TreeAut.Fin2.grigorchukB • w =
      TreeAut.prependWord [0] (TreeAut.Fin2.grigorchukA • TreeAut.wordDrop w 1) := by
    conv_lhs => rw [hw']
    rw [TreeAut.smul_prependWord, TreeAut.apply_singleton,
      TreeAut.Fin2.firstLevelPerm_grigorchukB, TreeAut.restrict_singleton,
      TreeAut.Fin2.restrictLetter_grigorchukB_zero]; rfl
  have hcw : TreeAut.Fin2.grigorchukC • w =
      TreeAut.prependWord [0] (TreeAut.Fin2.grigorchukA • TreeAut.wordDrop w 1) := by
    conv_lhs => rw [hw']
    rw [TreeAut.smul_prependWord, TreeAut.apply_singleton,
      TreeAut.Fin2.firstLevelPerm_grigorchukC, TreeAut.restrict_singleton,
      TreeAut.Fin2.restrictLetter_grigorchukC_zero]; rfl
  have hdw : TreeAut.Fin2.grigorchukD • w = w := by
    conv_lhs => rw [hw']
    rw [TreeAut.smul_prependWord, TreeAut.apply_singleton,
      TreeAut.Fin2.firstLevelPerm_grigorchukD, TreeAut.restrict_singleton,
      TreeAut.Fin2.restrictLetter_grigorchukD_zero, one_smul]
    exact hw'.symm
  obtain ⟨ha, hpa, hza⟩ := grigorchukA_step hr
  have hp0 : evParity w = evParity (TreeAut.wordDrop w 1) := by
    conv_lhs => rw [hw', evParity_prependWord_zero hr]
  have hz0 : evIndex w =
      -2 * evIndex (TreeAut.wordDrop w 1) - evParity (TreeAut.wordDrop w 1) := by
    conv_lhs => rw [hw', evIndex_prependWord_zero hr]
  have hgood : ∀ s : TreeAut (Fin 2),
      s • w = TreeAut.prependWord [0] (TreeAut.Fin2.grigorchukA • TreeAut.wordDrop w 1) →
      IsGoodBCDShift s w := fun s hs ↦ by
    refine ⟨by rw [hs]; exact prependWord_singleton_mem_evZeroWords 0 ha, ?_, ?_⟩
    · rw [hs, evParity_prependWord_zero ha, hpa, hp0]
    · rw [hs, evIndex_prependWord_zero ha, hpa, hp0, hz0]; linarith [hza]
  exact ⟨hdw, hgood _ hbw, hgood _ hcw⟩

private lemma bcd_step_aux (N : ℕ) : ∀ (w : ℕ → Fin 2) (_hN : ∀ n ≥ N, w n = 0),
    (TreeAut.Fin2.grigorchukD • w = w ∧
      IsGoodBCDShift TreeAut.Fin2.grigorchukB w ∧
      IsGoodBCDShift TreeAut.Fin2.grigorchukC w) ∨
    (TreeAut.Fin2.grigorchukB • w = w ∧
      IsGoodBCDShift TreeAut.Fin2.grigorchukC w ∧
      IsGoodBCDShift TreeAut.Fin2.grigorchukD w) ∨
    (TreeAut.Fin2.grigorchukC • w = w ∧
      IsGoodBCDShift TreeAut.Fin2.grigorchukB w ∧
      IsGoodBCDShift TreeAut.Fin2.grigorchukD w) := by
  induction N with
  | zero => intro w hN; exact Or.inl (bcd_step_head_zero ⟨0, hN⟩ (hN 0 le_rfl))
  | succ N ih =>
    intro w hN
    rcases fin2_eq_zero_or_one (w 0) with h0 | h0
    · exact Or.inl (bcd_step_head_zero ⟨N + 1, hN⟩ h0)
    · have hw' : w = TreeAut.prependWord [1] (TreeAut.wordDrop w 1) := by
        conv_rhs => rw [← h0, prependWord_head_tail w]
      have hrN : ∀ n ≥ N, TreeAut.wordDrop w 1 n = 0 := fun n hn ↦ hN (1 + n) (by omega)
      have hbw : TreeAut.Fin2.grigorchukB • TreeAut.prependWord [1] (TreeAut.wordDrop w 1) =
          TreeAut.prependWord [1] (TreeAut.Fin2.grigorchukC • TreeAut.wordDrop w 1) := by
        rw [TreeAut.smul_prependWord, TreeAut.apply_singleton,
          TreeAut.Fin2.firstLevelPerm_grigorchukB, TreeAut.restrict_singleton,
          TreeAut.Fin2.restrictLetter_grigorchukB_one]; rfl
      have hcw : TreeAut.Fin2.grigorchukC • TreeAut.prependWord [1] (TreeAut.wordDrop w 1) =
          TreeAut.prependWord [1] (TreeAut.Fin2.grigorchukD • TreeAut.wordDrop w 1) := by
        rw [TreeAut.smul_prependWord, TreeAut.apply_singleton,
          TreeAut.Fin2.firstLevelPerm_grigorchukC, TreeAut.restrict_singleton,
          TreeAut.Fin2.restrictLetter_grigorchukC_one]; rfl
      have hdw : TreeAut.Fin2.grigorchukD • TreeAut.prependWord [1] (TreeAut.wordDrop w 1) =
          TreeAut.prependWord [1] (TreeAut.Fin2.grigorchukB • TreeAut.wordDrop w 1) := by
        rw [TreeAut.smul_prependWord, TreeAut.apply_singleton,
          TreeAut.Fin2.firstLevelPerm_grigorchukD, TreeAut.restrict_singleton,
          TreeAut.Fin2.restrictLetter_grigorchukD_one]; rfl
      rcases ih (TreeAut.wordDrop w 1) hrN with ⟨hd, hb, hc⟩ | ⟨hb, hc, hd⟩ | ⟨hc, hb, hd⟩
      · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
        · conv_lhs => rw [hw']; rw [hcw, hd, ← hw']
        · rw [hw']; exact isGoodBCDShift_prependOne ⟨N, hrN⟩ hbw hc
        · rw [hw']; exact isGoodBCDShift_prependOne ⟨N, hrN⟩ hdw hb
      · refine Or.inl ⟨?_, ?_, ?_⟩
        · conv_lhs => rw [hw']; rw [hdw, hb, ← hw']
        · rw [hw']; exact isGoodBCDShift_prependOne ⟨N, hrN⟩ hbw hc
        · rw [hw']; exact isGoodBCDShift_prependOne ⟨N, hrN⟩ hcw hd
      · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
        · conv_lhs => rw [hw']; rw [hbw, hc, ← hw']
        · rw [hw']; exact isGoodBCDShift_prependOne ⟨N, hrN⟩ hcw hd
        · rw [hw']; exact isGoodBCDShift_prependOne ⟨N, hrN⟩ hdw hb

private lemma grigorchukGens_smul_mem_evZeroWords {g : TreeAut.Fin2.grigorchukGroup}
    {w : ℕ → Fin 2} (hw : w ∈ evZeroWords) : g • w ∈ evZeroWords := by
  have hgen : ∀ s ∈ (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup),
      ∀ u : ℕ → Fin 2, u ∈ evZeroWords → s • u ∈ evZeroWords := by
    intro s hs u hu
    obtain ⟨N, hN⟩ := mem_evZeroWords_iff.mp hu
    rcases mem_grigorchukGens_iff.mp (Finset.mem_coe.mp hs) with
      rfl | rfl | rfl | rfl | rfl
    · simpa using hu
    · exact (grigorchukA_step hu).1
    · rcases bcd_step_aux N u hN with ⟨_, hb, _⟩ | ⟨hb, _, _⟩ | ⟨_, hb, _⟩
      · exact hb.1
      · change TreeAut.Fin2.grigorchukB • u = u at hb
        change TreeAut.Fin2.grigorchukB • u ∈ evZeroWords; rw [hb]; exact hu
      · exact hb.1
    · rcases bcd_step_aux N u hN with ⟨_, _, hc⟩ | ⟨_, hc, _⟩ | ⟨hc, _, _⟩
      · exact hc.1
      · exact hc.1
      · change TreeAut.Fin2.grigorchukC • u = u at hc
        change TreeAut.Fin2.grigorchukC • u ∈ evZeroWords; rw [hc]; exact hu
    · rcases bcd_step_aux N u hN with ⟨hd, _, _⟩ | ⟨_, _, hd⟩ | ⟨_, _, hd⟩
      · change TreeAut.Fin2.grigorchukD • u = u at hd
        change TreeAut.Fin2.grigorchukD • u ∈ evZeroWords; rw [hd]; exact hu
      · exact hd.1
      · exact hd.1
  have hgmem : g ∈ Subgroup.closure (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup) :=
    closure_grigorchukGens_eq_top ▸ Subgroup.mem_top g
  have hboth : (∀ u : ℕ → Fin 2, u ∈ evZeroWords → g • u ∈ evZeroWords) ∧
      (∀ u : ℕ → Fin 2, u ∈ evZeroWords → g⁻¹ • u ∈ evZeroWords) := by
    induction hgmem using Subgroup.closure_induction with
    | mem s hs =>
      exact ⟨hgen s hs, hgen s⁻¹ (inv_grigorchukGens_eq ▸ Set.inv_mem_inv.mpr hs)⟩
    | one => exact ⟨fun _ hu ↦ by simpa using hu, fun _ hu ↦ by simpa using hu⟩
    | mul x y _ _ ihx ihy =>
      exact ⟨fun u hu ↦ by rw [mul_smul]; exact ihx.1 _ (ihy.1 _ hu),
        fun u hu ↦ by rw [mul_inv_rev, mul_smul]; exact ihy.2 _ (ihx.2 _ hu)⟩
    | inv x _ ihx => exact ⟨ihx.2, fun u hu ↦ by rw [inv_inv]; exact ihx.1 _ hu⟩
  exact hboth.1 w hw

private lemma isGoodBCDShift_step_le {s : TreeAut (Fin 2)} {w : ℕ → Fin 2}
    (hw : w ∈ evZeroWords) (hgood : IsGoodBCDShift s w) :
    |evIndex (s • w) - evIndex w| ≤ 1 := by
  rw [hgood.2.2]
  rcases evParity_zero_or_one hw with h | h <;> simp [h]

private lemma grayIndex_smul_grigorchukGens_step {s : TreeAut.Fin2.grigorchukGroup}
    (hs : s ∈ grigorchukGens) {w : ℕ → Fin 2} (hw : w ∈ evZeroWords) :
    |evIndex (s • w) - evIndex w| ≤ 1 := by
  obtain ⟨N, hN⟩ := mem_evZeroWords_iff.mp hw
  rcases mem_grigorchukGens_iff.mp hs with rfl | rfl | rfl | rfl | rfl
  · simp
  · change |evIndex (TreeAut.Fin2.grigorchukA • w) - evIndex w| ≤ 1
    rw [(grigorchukA_step hw).2.2]
    rcases evParity_zero_or_one hw with h | h <;> simp [h]
  · rcases bcd_step_aux N w hN with ⟨_, hb, _⟩ | ⟨hb, _, _⟩ | ⟨_, hb, _⟩
    · exact isGoodBCDShift_step_le hw hb
    · simp [show (grigorchukGenB • w : ℕ → Fin 2) = w from hb]
    · exact isGoodBCDShift_step_le hw hb
  · rcases bcd_step_aux N w hN with ⟨_, _, hc⟩ | ⟨_, hc, _⟩ | ⟨hc, _, _⟩
    · exact isGoodBCDShift_step_le hw hc
    · exact isGoodBCDShift_step_le hw hc
    · simp [show (grigorchukGenC • w : ℕ → Fin 2) = w from hc]
  · rcases bcd_step_aux N w hN with ⟨hd, _, _⟩ | ⟨_, _, hd⟩ | ⟨_, _, hd⟩
    · simp [show (grigorchukGenD • w : ℕ → Fin 2) = w from hd]
    · exact isGoodBCDShift_step_le hw hd
    · exact isGoodBCDShift_step_le hw hd

private lemma exists_grigorchukGen_step_pm_one {w : ℕ → Fin 2} (hw : w ∈ evZeroWords) :
    (∃ s ∈ grigorchukGens, evIndex (s • w) = evIndex w + 1) ∧
    (∃ s ∈ grigorchukGens, evIndex (s • w) = evIndex w - 1) := by
  obtain ⟨N, hN⟩ := mem_evZeroWords_iff.mp hw
  have ha : evIndex (grigorchukGenA • w) - evIndex w = 2 * evParity w - 1 :=
    (grigorchukA_step hw).2.2
  have hex_bcd : ∃ s ∈ grigorchukGens, evIndex (s • w) - evIndex w = 1 - 2 * evParity w := by
    rcases bcd_step_aux N w hN with ⟨_, ⟨_, _, hzb⟩, _⟩ | ⟨_, ⟨_, _, hzc⟩, _⟩ |
        ⟨_, ⟨_, _, hzb⟩, _⟩
    · exact ⟨grigorchukGenB, grigorchukGenB_mem_grigorchukGens, hzb⟩
    · exact ⟨grigorchukGenC, grigorchukGenC_mem_grigorchukGens, hzc⟩
    · exact ⟨grigorchukGenB, grigorchukGenB_mem_grigorchukGens, hzb⟩
  obtain ⟨s, hs, hzs⟩ := hex_bcd
  rcases evParity_zero_or_one hw with hp | hp
  · exact ⟨⟨s, hs, by omega⟩, ⟨grigorchukGenA, grigorchukGenA_mem_grigorchukGens, by omega⟩⟩
  · exact ⟨⟨grigorchukGenA, grigorchukGenA_mem_grigorchukGens, by omega⟩, ⟨s, hs, by omega⟩⟩

private lemma exists_word_step_int (k : ℕ) (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) :
    ∀ {w : ℕ → Fin 2} (_hw : w ∈ evZeroWords),
      ∃ g : TreeAut.Fin2.grigorchukGroup,
        Group.wordLength (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup) g ≤ k ∧
        evIndex (g • w) = evIndex w + sg * k := by
  induction k with
  | zero => intro w _; exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    intro w hw
    obtain ⟨g', hlen, hg'⟩ := ih hw
    obtain ⟨⟨s₁, hs₁, h1⟩, ⟨s₂, hs₂, h2⟩⟩ :=
      exists_grigorchukGen_step_pm_one (grigorchukGens_smul_mem_evZeroWords hw)
    have hstep : ∃ s ∈ grigorchukGens, evIndex ((s * g') • w) = evIndex w + sg * (k + 1 : ℕ) := by
      rcases hsg with rfl | rfl
      · refine ⟨s₁, hs₁, ?_⟩; rw [mul_smul, h1, hg']; push_cast; ring
      · refine ⟨s₂, hs₂, ?_⟩; rw [mul_smul, h2, hg']; push_cast; ring
    obtain ⟨s, hs, hval⟩ := hstep
    refine ⟨s * g', ?_, hval⟩
    calc
      Group.wordLength (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup) (s * g')
          ≤ Group.wordLength (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup) s +
            Group.wordLength (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup) g' :=
              Group.wordLength_mul_le closure_grigorchukGens_eq_top s g'
      _ ≤ 1 + k := Nat.add_le_add (Group.wordLength_le_of_mem_symmUnit_pow
            (Monoid.mem_pow_iff_exists_isWordOver.mpr
              ⟨[s], Monoid.IsWordOver.singleton (Group.subset_symmUnit _ hs), rfl⟩)) hlen
      _ = k + 1 := Nat.add_comm 1 k

/-- The Grigorchuk group orbit of `zerosInfWord` equals the set `evZeroWords` of eventually-zero
binary sequences. -/
theorem orbit_zerosInfWord_eq_evZero :
    MulAction.orbit TreeAut.Fin2.grigorchukGroup zerosInfWord = evZeroWords := by
  ext w
  constructor
  · rintro ⟨g, rfl⟩; exact grigorchukGens_smul_mem_evZeroWords zerosInfWord_mem_evZeroWords
  · intro hw
    let z : ℤ := evIndex w
    have hz0 : evIndex zerosInfWord = 0 := by
      rw [evIndex_eq zerosInfWord_mem_evZeroWords, grayIndex_zerosInfWord]
    by_cases hz : 0 ≤ z
    · obtain ⟨g, _, hg⟩ :=
        exists_word_step_int z.toNat 1 (Or.inl rfl) zerosInfWord_mem_evZeroWords
      have hzinj : (⟨g • zerosInfWord,
          grigorchukGens_smul_mem_evZeroWords zerosInfWord_mem_evZeroWords⟩ : evZeroWords) =
            ⟨w, hw⟩ := by
        apply grayIndex_injective
        rw [← evIndex_eq, ← evIndex_eq, hg, hz0, zero_add, one_mul, Int.toNat_of_nonneg hz]
      exact ⟨g, congrArg Subtype.val hzinj⟩
    · obtain ⟨g, _, hg⟩ :=
        exists_word_step_int (-z).toNat (-1) (Or.inr rfl) zerosInfWord_mem_evZeroWords
      have hzinj : (⟨g • zerosInfWord,
          grigorchukGens_smul_mem_evZeroWords zerosInfWord_mem_evZeroWords⟩ : evZeroWords) =
            ⟨w, hw⟩ := by
        apply grayIndex_injective
        rw [← evIndex_eq, ← evIndex_eq, hg, hz0, zero_add, Int.toNat_of_nonneg (by omega)]
        dsimp [z]; ring
      exact ⟨g, congrArg Subtype.val hzinj⟩

/-- The reflected Gray-code coordinate restricted to
`MulAction.orbit grigorchukGroup zerosInfWord`. -/
def grayIndexOrbit (u : MulAction.orbit TreeAut.Fin2.grigorchukGroup zerosInfWord) : ℤ :=
  grayIndex ⟨u.1, orbit_zerosInfWord_eq_evZero ▸ u.2⟩

/-- Definitional unfolding of `grayIndexOrbit`. -/
theorem grayIndexOrbit_def :
    grayIndexOrbit = fun u : MulAction.orbit TreeAut.Fin2.grigorchukGroup zerosInfWord ↦
      grayIndex ⟨u.1, orbit_zerosInfWord_eq_evZero ▸ u.2⟩ := by rfl

/-- Evaluation of `grayIndexOrbit`. -/
@[simp, grind =]
theorem grayIndexOrbit_apply (u : MulAction.orbit TreeAut.Fin2.grigorchukGroup zerosInfWord) :
    grayIndexOrbit u = grayIndex ⟨u.1, orbit_zerosInfWord_eq_evZero ▸ u.2⟩ := by rfl

/-- `grayIndexOrbit` is surjective onto `ℤ`. -/
theorem surjective_grayIndexOrbit : Function.Surjective grayIndexOrbit := by
  intro z
  obtain ⟨l, hl⟩ := exists_grayIndexList_eq z
  let w := TreeAut.prependWord l zerosInfWord
  have hN : ∀ n ≥ l.length, w n = 0 := fun n hn ↦ by
    dsimp only [w]; rw [TreeAut.prependWord_of_le hn]; rfl
  have hw : w ∈ evZeroWords := mem_evZeroWords_iff.mpr ⟨l.length, hN⟩
  have hpref : TreeAut.wordPrefix w l.length = l := TreeAut.wordPrefix_prependWord_self l _
  refine ⟨⟨w, orbit_zerosInfWord_eq_evZero ▸ hw⟩, ?_⟩
  rw [grayIndexOrbit_apply, grayIndex_eq_grayIndexList hN, hpref, hl]

/-- Exact distance formula in the Schreier graph of `grigorchukGroup` on the orbit of
`zerosInfWord`: graph distance equals `|(grayIndexOrbit u - grayIndexOrbit v).natAbs|`. -/
theorem dist_leftSchreier_zerosInfWord_eq_natAbs
    (u v : MulAction.orbit TreeAut.Fin2.grigorchukGroup zerosInfWord) :
    (SimpleGraph.leftSchreier TreeAut.Fin2.grigorchukGroup
      (X := MulAction.orbit TreeAut.Fin2.grigorchukGroup zerosInfWord)
      (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup)).dist u v =
      (grayIndexOrbit u - grayIndexOrbit v).natAbs := by
  let Γ := SimpleGraph.leftSchreier TreeAut.Fin2.grigorchukGroup
    (X := MulAction.orbit TreeAut.Fin2.grigorchukGroup zerosInfWord)
    (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup)
  have hu : u.1 ∈ evZeroWords := orbit_zerosInfWord_eq_evZero ▸ u.2
  have hv : v.1 ∈ evZeroWords := orbit_zerosInfWord_eq_evZero ▸ v.2
  have hgiu : grayIndexOrbit u = evIndex u.1 := by rw [grayIndexOrbit_apply, evIndex_eq hu]
  have hgiv : grayIndexOrbit v = evIndex v.1 := by rw [grayIndexOrbit_apply, evIndex_eq hv]
  have hle : Γ.dist u v ≤ (grayIndexOrbit u - grayIndexOrbit v).natAbs := by
    let Δ : ℤ := grayIndexOrbit v - grayIndexOrbit u
    have hnat : (grayIndexOrbit u - grayIndexOrbit v).natAbs = Δ.natAbs := by
      rw [← Int.natAbs_neg]; congr 1; omega
    rw [hnat]
    by_cases hΔ : 0 ≤ Δ
    · obtain ⟨g, hlen, hg⟩ := exists_word_step_int Δ.natAbs 1 (Or.inl rfl) hu
      have hgu : g • u = v := by
        apply Subtype.ext
        have hinj : (⟨g • u.1, grigorchukGens_smul_mem_evZeroWords hu⟩ : evZeroWords) =
            ⟨v.1, hv⟩ := by
          apply grayIndex_injective
          rw [← evIndex_eq, ← evIndex_eq, hg, ← hgiu, ← hgiv, one_mul,
            Int.natCast_natAbs, abs_of_nonneg hΔ]
          dsimp [Δ]; omega
        simpa using congrArg Subtype.val hinj
      rw [← hgu]
      exact (dist_smul_le_wordLength closure_grigorchukGens_eq_top u g).trans hlen
    · obtain ⟨g, hlen, hg⟩ := exists_word_step_int Δ.natAbs (-1) (Or.inr rfl) hu
      have hgu : g • u = v := by
        apply Subtype.ext
        have hinj : (⟨g • u.1, grigorchukGens_smul_mem_evZeroWords hu⟩ : evZeroWords) =
            ⟨v.1, hv⟩ := by
          apply grayIndex_injective
          rw [← evIndex_eq, ← evIndex_eq, hg, ← hgiu, ← hgiv,
            Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hΔ)]
          dsimp [Δ]; omega
        simpa using congrArg Subtype.val hinj
      rw [← hgu]
      exact (dist_smul_le_wordLength closure_grigorchukGens_eq_top u g).trans hlen
  have hge : (grayIndexOrbit u - grayIndexOrbit v).natAbs ≤ Γ.dist u v := by
    have hwalk : ∀ {x y : MulAction.orbit TreeAut.Fin2.grigorchukGroup zerosInfWord}
        (p : Γ.Walk x y), (grayIndexOrbit x - grayIndexOrbit y).natAbs ≤ p.length := by
      intro x y p
      induction p with
      | nil => simp
      | @cons x y z hadj p' ih =>
        rw [SimpleGraph.leftSchreier_adj_of_symm TreeAut.Fin2.grigorchukGroup
          inv_grigorchukGens_eq] at hadj
        obtain ⟨_, s, hs, rfl⟩ := hadj
        have hx : x.1 ∈ evZeroWords := orbit_zerosInfWord_eq_evZero ▸ x.2
        have hstep := grayIndex_smul_grigorchukGens_step (Finset.mem_coe.mp hs) hx
        have hdiff : |grayIndexOrbit x - grayIndexOrbit (s • x)| ≤ 1 := by
          rw [grayIndexOrbit_apply x, grayIndexOrbit_apply (s • x), ← evIndex_eq hx]
          change |evIndex x.1 - grayIndex ⟨s • x.1, _⟩| ≤ 1
          rw [← evIndex_eq (grigorchukGens_smul_mem_evZeroWords hx), abs_sub_comm]
          exact hstep
        have htri : |grayIndexOrbit x - grayIndexOrbit z| ≤
            |grayIndexOrbit x - grayIndexOrbit (s • x)| +
              |grayIndexOrbit (s • x) - grayIndexOrbit z| := by
          simpa [sub_add_sub_cancel] using abs_add_le
            (grayIndexOrbit x - grayIndexOrbit (s • x))
            (grayIndexOrbit (s • x) - grayIndexOrbit z)
        have hcast : ((grayIndexOrbit x - grayIndexOrbit z).natAbs : ℤ) ≤
            1 + ((grayIndexOrbit (s • x) - grayIndexOrbit z).natAbs : ℤ) := by
          rw [Int.natCast_natAbs, Int.natCast_natAbs]; linarith
        rw [SimpleGraph.Walk.length_cons]; omega
    obtain ⟨p, hp⟩ :=
      (connected_leftSchreier_grigorchukGens zerosInfWord).exists_walk_length_eq_dist u v
    exact (hwalk p).trans_eq hp
  exact le_antisymm hle hge

/-- Exact `(1, 0, 0)`-quasi-isometry (bijective graph isometry) from the Schreier graph of
`grigorchukGroup` on the `0^∞` orbit onto `ℤ`. -/
theorem intQuasiIsometry_grayIndexOrbit :
    IntQuasiIsometry (SimpleGraph.leftSchreier TreeAut.Fin2.grigorchukGroup
      (X := MulAction.orbit TreeAut.Fin2.grigorchukGroup zerosInfWord)
      (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup)) 1 0 0 grayIndexOrbit := by
  rw [intQuasiIsometry_iff]
  refine ⟨le_rfl, le_rfl, le_rfl, fun x y ↦ ?_, fun z ↦ ?_⟩
  · have hdist : ((SimpleGraph.leftSchreier TreeAut.Fin2.grigorchukGroup
        (X := MulAction.orbit TreeAut.Fin2.grigorchukGroup zerosInfWord)
        (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup)).dist x y : ℝ) =
        |(grayIndexOrbit x : ℝ) - grayIndexOrbit y| := by
      rw [dist_leftSchreier_zerosInfWord_eq_natAbs x y, ← Int.cast_natCast (R := ℝ),
        Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
    simp only [inv_one, one_mul, sub_zero, add_zero, hdist, le_refl, and_self]
  · obtain ⟨x, hx⟩ := surjective_grayIndexOrbit z
    exact ⟨x, by rw [hx]; simp⟩

/-- The Schreier graph of the First Grigorchuk group on the `0^∞` orbit is quasi-isometric to `ℤ`.
-/
theorem isQuasiIsometric_orbit_zerosInfWord_int :
    let : Fact
        (SimpleGraph.leftSchreier TreeAut.Fin2.grigorchukGroup
          (X := MulAction.orbit TreeAut.Fin2.grigorchukGroup zerosInfWord)
          (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup)).Connected :=
      ⟨connected_leftSchreier_grigorchukGens zerosInfWord⟩
    Metric.IsQuasiIsometric
      (SimpleGraph.leftSchreier TreeAut.Fin2.grigorchukGroup
        (X := MulAction.orbit TreeAut.Fin2.grigorchukGroup zerosInfWord)
        (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup)).WithGraphDist
      ℤ := by
  let : Fact
      (SimpleGraph.leftSchreier TreeAut.Fin2.grigorchukGroup
        (X := MulAction.orbit TreeAut.Fin2.grigorchukGroup zerosInfWord)
        (grigorchukGens : Set TreeAut.Fin2.grigorchukGroup)).Connected :=
    ⟨connected_leftSchreier_grigorchukGens zerosInfWord⟩
  exact intQuasiIsometry_grayIndexOrbit.isQuasiIsometric

end ZerosOrbitAndGrayCode

end Papers.arxiv_2101_02042

end

end
