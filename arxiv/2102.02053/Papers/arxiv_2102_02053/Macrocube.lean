module

public import Papers.arxiv_2102_02053.CellularCoarse
public import Mathlib.Data.Finsupp.WellFounded
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Macrocubes, Cellular Ordinal Embeddings, and Theorems 2–3

This module formalizes the macrocube construction and Theorems 2–3 from Section 3 of Igor Protasov,
*Selectors and orderings of coarse spaces* (`main.tex`,
arXiv:2102.02053): the macrocube $(\kappa^{<\gamma}, \mathcal{K}_\gamma)$, its colexicographic
well-ordering $\preceq$ compatible with $\mathcal{K}_\gamma$, injective coarse (asymorphic)
embeddings of arbitrary cellular ordinal spaces into $(\kappa^{<\gamma}, \mathcal{K}_\gamma)$,
Theorem 2 (every cellular ordinal space admits a compatible well-ordering), Theorem 3 (every
cellular ordinal space admits a global selector), non-discrete cellular ordinal witnesses, and
counterexamples and sharp repairs for two Section 3 source discrepancies concerning macrocube
entourages and target cofinality.

## Main declarations

- **Macrocube and compatible colexicographic well-order**:
  - `Papers.arxiv_2102_02053.Macrocube`, `Papers.arxiv_2102_02053.ordZero`,
    `Papers.arxiv_2102_02053.Macrocube.zero`, `Papers.arxiv_2102_02053.Macrocube.single`,
    `Papers.arxiv_2102_02053.macrocubeToOrdFinsupp`,
    `Papers.arxiv_2102_02053.macrocubeToOrdFinsupp_injective`,
    `Papers.arxiv_2102_02053.instLinearOrderMacrocube`,
    `Papers.arxiv_2102_02053.instWellFoundedLTMacrocube`,
    `Papers.arxiv_2102_02053.macrocube_lt_iff`.
  - `Papers.arxiv_2102_02053.macrocubeEntourage`, `Papers.arxiv_2102_02053.macrocubeCoarse`,
    `Papers.arxiv_2102_02053.isControlled_macrocubeCoarse_iff`,
    `Papers.arxiv_2102_02053.isConnected_macrocubeCoarse`,
    `Papers.arxiv_2102_02053.isCellularCoarse_macrocubeCoarse`,
    `Papers.arxiv_2102_02053.isOrdinalCoarse_macrocubeCoarse`,
    `Papers.arxiv_2102_02053.isCompatibleOrder_macrocubeCoarse`.
- **Embedding, Theorem 2, and Theorem 3**:
  - `Papers.arxiv_2102_02053.exists_isCoarseEmbedding_macrocube_of_indexed_base`,
    `Papers.arxiv_2102_02053.exists_isCoarseEmbedding_macrocube`,
    `Papers.arxiv_2102_02053.isAsymorphism_rangeFactorization_of_isCoarseEmbedding`,
    `Papers.arxiv_2102_02053.thm2_exists_compatible_wellOrder_of_cellular_ordinal`,
    `Papers.arxiv_2102_02053.thm3_admitsGlobalSelector_of_cellular_ordinal`.
- **Section 3 counterexamples, repairs, and non-discrete witness**:
  - `Papers.arxiv_2102_02053.macrocubeLitEntourage`,
    `Papers.arxiv_2102_02053.macrocubeLitCoarse`,
    `Papers.arxiv_2102_02053.not_isConnected_macrocubeLitCoarse_two_two`,
    `Papers.arxiv_2102_02053.not_isCompatibleOrder_macrocubeLitCoarse_two_two` ($\beta \le \alpha$
    vs. $\alpha < \beta$ in $K_\alpha$).
  - `Papers.arxiv_2102_02053.CountableBaseSpace`, `Papers.arxiv_2102_02053.cbEnt`,
    `Papers.arxiv_2102_02053.countableBaseSpaceCoarse`,
    `Papers.arxiv_2102_02053.isCellularCoarse_countableBaseSpaceCoarse`,
    `Papers.arxiv_2102_02053.isOrdinalCoarse_countableBaseSpaceCoarse`,
    `Papers.arxiv_2102_02053.mk_countableBaseSpace_eq_aleph_one`,
    `Papers.arxiv_2102_02053.not_exists_isCoarseEmbedding_macrocube_self_cardinal`,
    `Papers.arxiv_2102_02053.admitsGlobalSelector_countableBaseSpaceCoarse` (embedding target
    requires cofinality $\gamma$ rather than $|X|$, yet the space still admits a global selector).
  - `Papers.arxiv_2102_02053.not_isDiscreteCoarse_macrocubeCoarse_two_aleph0` (non-discrete
    cellular ordinal space admitting a global selector).

## Source correspondence

- Specification file: `main.tex` (Section 3, lines 458–517):
  - Macrocube $(\kappa^{<\gamma}, \mathcal{K}_\gamma)$ and colexicographic well-order $\preceq$:
    `Papers.arxiv_2102_02053.Macrocube`, `Papers.arxiv_2102_02053.macrocubeCoarse`,
    `Papers.arxiv_2102_02053.isCellularCoarse_macrocubeCoarse`,
    `Papers.arxiv_2102_02053.isOrdinalCoarse_macrocubeCoarse`,
    `Papers.arxiv_2102_02053.isCompatibleOrder_macrocubeCoarse`.
  - Embedding lemma and Theorem 2:
    `Papers.arxiv_2102_02053.exists_isCoarseEmbedding_macrocube`,
    `Papers.arxiv_2102_02053.thm2_exists_compatible_wellOrder_of_cellular_ordinal`.
  - Theorem 3: `Papers.arxiv_2102_02053.thm3_admitsGlobalSelector_of_cellular_ordinal`.

## Formalization notes

Two Section 3 discrepancies in `main.tex` are formalized with
explicit counterexamples and sharp repairs:
1. Lines 465–482 define $K_\alpha$ with $\beta \le \alpha$ instead of $\alpha < \beta$, which
   yields a disconnected non-compatible structure on $2^{<2}$.
2. Lines 493–494 embed every cellular ordinal space into $(\kappa^{<\kappa}, \mathcal{K}_\kappa)$
   with $\kappa = |X|$; $\mathbb{N} \times \omega_1$ with $E_n$ collapsing $[0, n] \times \omega_1$
   is cellular ordinal of cardinality $\aleph_1$ and cofinality $\aleph_0$, and does not coarsely
   embed into $\aleph_1^{<\aleph_1}$. Embedding into $\kappa^{<\gamma}$ with cofinality $\gamma$
   repairs the proof and yields Theorem 2 unconditionally.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2102_02053

open Set Function Cardinal Ordinal Order
open scoped SetRel
open CoarseSpace

section Macrocube

/-- The minimum element `0` of `o.ToType` when `0 < o`. -/
noncomputable def ordZero (o : Ordinal.{u}) (h : 0 < o) : o.ToType :=
  Ordinal.ToType.mk ⟨0, h⟩

@[simp] private lemma ordZero_symm (o : Ordinal.{u}) (h : 0 < o) :
    (Ordinal.ToType.mk.symm (ordZero o h) : Ordinal.{u}) = 0 := by
  simp [ordZero]

private lemma ordZero_le {o : Ordinal.{u}} (h : 0 < o) (v : o.ToType) : ordZero o h ≤ v := by
  change (Ordinal.ToType.mk ⟨0, h⟩) ≤ v
  rw [← OrderIso.le_symm_apply]
  exact (bot_le : (0 : Ordinal.{u}) ≤ _)

/-- The **macrocube** $\kappa^{<\gamma}$ for cardinals `κ, γ : Cardinal.{u}`: functions
`γ.ord.ToType → κ.ord.ToType` equal to `0` at all but finitely many coordinates. -/
structure Macrocube (κ γ : Cardinal.{u}) : Type u where
  /-- Underlying coordinate family `(x_α)_{α < γ}`. -/
  toFun : γ.ord.ToType → κ.ord.ToType
  /-- Finiteness of the nonzero support `{α < γ | x_α ≠ 0}`. -/
  finite_support : {i : γ.ord.ToType | ∃ h : 0 < κ.ord, toFun i ≠ ordZero κ.ord h}.Finite

/-- Extensionality for `Macrocube κ γ`: two elements are equal iff all coordinates agree. -/
@[ext] theorem Macrocube.ext {κ γ : Cardinal.{u}} {x y : Macrocube κ γ}
    (h : ∀ i : γ.ord.ToType, x.toFun i = y.toFun i) : x = y := by
  cases x; cases y; congr; exact funext h

namespace Macrocube

/-- The all-zero element `0` of `Macrocube κ γ` when `0 < κ.ord`. -/
noncomputable def zero (κ γ : Cardinal.{u}) (hκ : 0 < κ.ord) : Macrocube κ γ where
  toFun := fun _ ↦ ordZero κ.ord hκ
  finite_support := by simp

@[simp] theorem toFun_zero {κ γ : Cardinal.{u}} (hκ : 0 < κ.ord) (i : γ.ord.ToType) :
    (zero κ γ hκ).toFun i = ordZero κ.ord hκ := rfl

/-- Single-coordinate element `single i v` of `Macrocube κ γ`, equal to `v` at `i` and `0`
elsewhere. -/
noncomputable def single {κ γ : Cardinal.{u}} (hκ : 0 < κ.ord)
    (i : γ.ord.ToType) (v : κ.ord.ToType) : Macrocube κ γ where
  toFun := fun j ↦ if j = i then v else ordZero κ.ord hκ
  finite_support := (finite_singleton i).subset fun j ⟨_, hj⟩ ↦ by
    by_contra hji
    exact hj (ite_eq_right_iff.mpr fun h ↦ (hji h).elim)

@[simp] theorem toFun_single_self {κ γ : Cardinal.{u}} (hκ : 0 < κ.ord)
    (i : γ.ord.ToType) (v : κ.ord.ToType) :
    (single hκ i v).toFun i = v := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

@[simp] theorem toFun_single_ne {κ γ : Cardinal.{u}} (hκ : 0 < κ.ord)
    {i j : γ.ord.ToType} (hji : j ≠ i) (v : κ.ord.ToType) :
    (single hκ i v).toFun j = ordZero κ.ord hκ := ite_eq_right_iff.mpr fun h ↦ (hji h).elim

end Macrocube

/-- Embed `Macrocube κ γ` into `Colex (γ.ord.ToType →₀ Ordinal.{u})` to equip it with the
colexicographic linear well-ordering. -/
noncomputable def macrocubeToOrdFinsupp {κ γ : Cardinal.{u}} (x : Macrocube κ γ) :
    Colex (γ.ord.ToType →₀ Ordinal.{u}) :=
  toColex <| Finsupp.onFinset x.finite_support.toFinset
    (fun i ↦ (Ordinal.ToType.mk.symm (x.toFun i) : Ordinal.{u})) fun i hi ↦ by
      rw [Set.Finite.mem_toFinset]
      have hk : 0 < κ.ord :=
        lt_of_le_of_lt (bot_le : (0 : Ordinal) ≤ _) (Ordinal.ToType.mk.symm (x.toFun i)).2
      refine ⟨hk, fun heq ↦ hi ?_⟩
      rw [heq, ordZero_symm]

/-- `macrocubeToOrdFinsupp` is injective. -/
theorem macrocubeToOrdFinsupp_injective (κ γ : Cardinal.{u}) :
    Function.Injective (macrocubeToOrdFinsupp : Macrocube κ γ → _) := by
  intro x y hxy
  apply Macrocube.ext
  intro i
  have h1 : (ofColex (macrocubeToOrdFinsupp x)) i = (ofColex (macrocubeToOrdFinsupp y)) i :=
    congrArg (fun f ↦ (ofColex f) i) hxy
  simp only [macrocubeToOrdFinsupp, ofColex_toColex, Finsupp.onFinset_apply] at h1
  exact Ordinal.ToType.mk.symm.injective (Subtype.ext h1)

/-- The colexicographic linear order $\preceq$ on `Macrocube κ γ`: comparing the largest
coordinate at which two elements differ. -/
noncomputable instance instLinearOrderMacrocube (κ γ : Cardinal.{u}) :
    LinearOrder (Macrocube κ γ) :=
  LinearOrder.lift' macrocubeToOrdFinsupp (macrocubeToOrdFinsupp_injective κ γ)

/-- Characterization of strict colexicographic inequality `x < y` on `Macrocube κ γ`. -/
theorem macrocube_lt_iff {κ γ : Cardinal.{u}} {x y : Macrocube κ γ} :
    x < y ↔ ∃ i : γ.ord.ToType, (∀ j : γ.ord.ToType, i < j → x.toFun j = y.toFun j) ∧
      x.toFun i < y.toFun i := by
  rw [show (x < y) ↔ (macrocubeToOrdFinsupp x < macrocubeToOrdFinsupp y) from Iff.rfl,
    Finsupp.Colex.lt_iff]
  constructor
  · rintro ⟨i, hij, hi⟩
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · have h1 := hij j hj
      simp only [macrocubeToOrdFinsupp, ofColex_toColex, Finsupp.onFinset_apply] at h1
      exact Ordinal.ToType.mk.symm.injective (Subtype.ext h1)
    · simp only [macrocubeToOrdFinsupp, ofColex_toColex, Finsupp.onFinset_apply] at hi
      exact Ordinal.ToType.mk.symm.lt_iff_lt.mp hi
  · rintro ⟨i, hij, hi⟩
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · simp only [macrocubeToOrdFinsupp, ofColex_toColex, Finsupp.onFinset_apply, hij j hj]
    · simp only [macrocubeToOrdFinsupp, ofColex_toColex, Finsupp.onFinset_apply]
      exact Ordinal.ToType.mk.symm.lt_iff_lt.mpr hi

/-- The colexicographic linear order on `Macrocube κ γ` is a well-ordering. -/
instance instWellFoundedLTMacrocube (κ γ : Cardinal.{u}) :
    WellFoundedLT (Macrocube κ γ) :=
  let hwfColex : WellFoundedLT (Colex (γ.ord.ToType →₀ Ordinal.{u})) :=
    Finsupp.Lex.wellFounded' (fun _ ↦ not_lt_of_ge (bot_le : (0 : Ordinal.{u}) ≤ _))
      Ordinal.lt_wf
      (wellFounded_lt : WellFounded (· < · : γ.ord.ToType → γ.ord.ToType → Prop))
  InvImage.wf macrocubeToOrdFinsupp hwfColex

/-- The basic macrocube entourage $K_\alpha = \{(x, y) \mid \forall \beta,\ \alpha < \beta \to
x_\beta = y_\beta\}$ on `Macrocube κ γ`. -/
def macrocubeEntourage (κ γ : Cardinal.{u}) (α : γ.ord.ToType) :
    SetRel (Macrocube κ γ) (Macrocube κ γ) :=
  {p : Macrocube κ γ × Macrocube κ γ | ∀ β : γ.ord.ToType, α < β → p.1.toFun β = p.2.toFun β}

theorem macrocubeEntourage_def (κ γ : Cardinal.{u}) (α : γ.ord.ToType) :
    macrocubeEntourage κ γ α =
      {p : Macrocube κ γ × Macrocube κ γ | ∀ β : γ.ord.ToType, α < β → p.1.toFun β = p.2.toFun β} :=
  rfl

@[simp, grind =] theorem mem_macrocubeEntourage_iff {κ γ : Cardinal.{u}} {α : γ.ord.ToType}
    {x y : Macrocube κ γ} :
    (x, y) ∈ macrocubeEntourage κ γ α ↔ ∀ β : γ.ord.ToType, α < β → x.toFun β = y.toFun β :=
  Iff.rfl

/-- Each macrocube entourage `macrocubeEntourage κ γ α` is an equivalence relation. -/
theorem macrocubeEntourage_equivalence (κ γ : Cardinal.{u}) (α : γ.ord.ToType) :
    (macrocubeEntourage κ γ α).IsRefl ∧ (macrocubeEntourage κ γ α).IsSymm ∧
      (macrocubeEntourage κ γ α).IsTrans :=
  ⟨⟨fun _ _ _ ↦ rfl⟩, ⟨fun _ _ h β hβ ↦ (h β hβ).symm⟩,
    ⟨fun _ _ _ h₁ h₂ β hβ ↦ (h₁ β hβ).trans (h₂ β hβ)⟩⟩

/-- Monotonicity of `macrocubeEntourage κ γ α` in `α`. -/
theorem macrocubeEntourage_mono {κ γ : Cardinal.{u}} {α₁ α₂ : γ.ord.ToType} (h : α₁ ≤ α₂) :
    macrocubeEntourage κ γ α₁ ⊆ macrocubeEntourage κ γ α₂ := fun _ hp β hβ ↦
  hp β (h.trans_lt hβ)

/-- The **macrocube coarse structure** $\mathcal{K}_\gamma$ on `Macrocube κ γ`, generated by
`{macrocubeEntourage κ γ α | α : γ.ord.ToType}`. -/
@[instance_reducible] def macrocubeCoarse (κ γ : Cardinal.{u}) : CoarseSpace (Macrocube κ γ) :=
  generateFrom (Set.range (macrocubeEntourage κ γ))

/-- A binary relation on `Macrocube κ γ` is controlled in `macrocubeCoarse κ γ` iff it is
contained in `macrocubeEntourage κ γ α` for some `α` (or in `SetRel.id` when `γ = 0`). -/
theorem isControlled_macrocubeCoarse_iff {κ γ : Cardinal.{u}}
    {E : SetRel (Macrocube κ γ) (Macrocube κ γ)} :
    @IsControlled (Macrocube κ γ) (macrocubeCoarse κ γ) E ↔
      (Nonempty γ.ord.ToType ∧ ∃ α : γ.ord.ToType, E ⊆ macrocubeEntourage κ γ α) ∨
        (IsEmpty γ.ord.ToType ∧ E ⊆ SetRel.id) := by
  by_cases hγ : Nonempty γ.ord.ToType
  · have hnot : ¬ IsEmpty γ.ord.ToType := not_isEmpty_iff.mpr hγ
    have hne : (Set.range (macrocubeEntourage κ γ)).Nonempty :=
      ⟨macrocubeEntourage κ γ (Classical.arbitrary γ.ord.ToType), ⟨_, rfl⟩⟩
    have hdir : DirectedOn (· ⊆ ·) (Set.range (macrocubeEntourage κ γ)) := by
      rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩
      exact ⟨macrocubeEntourage κ γ (max α₁ α₂), ⟨max α₁ α₂, rfl⟩,
        macrocubeEntourage_mono (le_max_left α₁ α₂),
        macrocubeEntourage_mono (le_max_right α₁ α₂)⟩
    have heq : ∀ F ∈ Set.range (macrocubeEntourage κ γ),
        F.IsRefl ∧ F.IsSymm ∧ F.IsTrans := by
      rintro _ ⟨α, rfl⟩; exact macrocubeEntourage_equivalence κ γ α
    rw [macrocubeCoarse, generateFrom_eq_of_isCellular_directed hne hdir heq]
    simp only [mem_range, exists_exists_eq_and, hγ, hnot, true_and, false_and, or_false]
  · have hemp_ty : IsEmpty γ.ord.ToType := not_nonempty_iff.mp hγ
    have hemp : Set.range (macrocubeEntourage κ γ) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨α, _⟩ ↦ hγ ⟨α⟩
    rw [macrocubeCoarse, hemp, generateFrom_empty, isControlled_bot_iff]
    simp only [hγ, hemp_ty, false_and, true_and, false_or]

private lemma isControlled_macrocubeCoarse_iff_of_nonempty {κ γ : Cardinal.{u}}
    (hγ : Nonempty γ.ord.ToType) {E : SetRel (Macrocube κ γ) (Macrocube κ γ)} :
    @IsControlled (Macrocube κ γ) (macrocubeCoarse κ γ) E ↔
      ∃ α : γ.ord.ToType, E ⊆ macrocubeEntourage κ γ α := by
  rw [isControlled_macrocubeCoarse_iff]
  have hnot : ¬ IsEmpty γ.ord.ToType := not_isEmpty_iff.mpr hγ
  simp only [hγ, hnot, true_and, false_and, or_false]

/-- Every macrocube `(Macrocube κ γ, macrocubeCoarse κ γ)` is coarsely connected. -/
theorem isConnected_macrocubeCoarse (κ γ : Cardinal.{u}) :
    @IsConnected (Macrocube κ γ) (macrocubeCoarse κ γ) := by
  classical
  let _ : CoarseSpace (Macrocube κ γ) := macrocubeCoarse κ γ
  refine IsConnected.mk fun x y ↦ ?_
  by_cases hγ : Nonempty γ.ord.ToType
  · rw [isControlled_macrocubeCoarse_iff_of_nonempty hγ]
    by_cases hκ : 0 < κ.ord
    · let Sx : Finset γ.ord.ToType := x.finite_support.toFinset
      let Sy : Finset γ.ord.ToType := y.finite_support.toFinset
      let S : Finset γ.ord.ToType := Sx ∪ Sy
      by_cases hS : S.Nonempty
      · refine ⟨S.max' hS, fun ⟨a, b⟩ hab ↦ ?_⟩
        rcases mem_singleton_iff.mp hab with ⟨rfl, rfl⟩
        intro β hβ
        have hβx : β ∉ Sx := fun hx ↦ hβ.not_ge (Finset.le_max' S β (Finset.mem_union_left _ hx))
        have hβy : β ∉ Sy := fun hy ↦ hβ.not_ge (Finset.le_max' S β (Finset.mem_union_right _ hy))
        have hx0 : x.toFun β = ordZero κ.ord hκ := by
          by_contra hxne
          exact hβx (x.finite_support.mem_toFinset.mpr ⟨hκ, hxne⟩)
        have hy0 : y.toFun β = ordZero κ.ord hκ := by
          by_contra hyne
          exact hβy (y.finite_support.mem_toFinset.mpr ⟨hκ, hyne⟩)
        exact hx0.trans hy0.symm
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        refine ⟨Classical.arbitrary γ.ord.ToType, fun ⟨a, b⟩ hab ↦ ?_⟩
        rcases mem_singleton_iff.mp hab with ⟨rfl, rfl⟩
        intro β _
        have hβx : β ∉ Sx := fun hx ↦ by
          have : β ∈ S := Finset.mem_union_left _ hx
          rw [hS] at this; exact Finset.notMem_empty β this
        have hβy : β ∉ Sy := fun hy ↦ by
          have : β ∈ S := Finset.mem_union_right _ hy
          rw [hS] at this; exact Finset.notMem_empty β this
        have hx0 : x.toFun β = ordZero κ.ord hκ := by
          by_contra hxne
          exact hβx (x.finite_support.mem_toFinset.mpr ⟨hκ, hxne⟩)
        have hy0 : y.toFun β = ordZero κ.ord hκ := by
          by_contra hyne
          exact hβy (y.finite_support.mem_toFinset.mpr ⟨hκ, hyne⟩)
        exact hx0.trans hy0.symm
    · have hemp : IsEmpty κ.ord.ToType :=
        ⟨fun v ↦ hκ (lt_of_le_of_lt (bot_le : (0 : Ordinal.{u}) ≤ _)
          (Ordinal.ToType.mk.symm v).2)⟩
      exact (hemp.false (x.toFun (Classical.arbitrary γ.ord.ToType))).elim
  · have hsub : Subsingleton (Macrocube κ γ) :=
      ⟨fun a b ↦ Macrocube.ext fun i ↦ (hγ ⟨i⟩).elim⟩
    rw [Subsingleton.elim x y]
    exact coarselyConnectedRel_refl y

/-- Every macrocube `(Macrocube κ γ, macrocubeCoarse κ γ)` is a cellular coarse space. -/
theorem isCellularCoarse_macrocubeCoarse (κ γ : Cardinal.{u}) :
    @IsCellularCoarse (Macrocube κ γ) (macrocubeCoarse κ γ) := by
  let _ : CoarseSpace (Macrocube κ γ) := macrocubeCoarse κ γ
  refine ⟨isConnected_macrocubeCoarse κ γ, ?_⟩
  by_cases hγ : Nonempty γ.ord.ToType
  · refine ⟨Set.range (macrocubeEntourage κ γ), ⟨?_, fun E hE ↦ ?_⟩, ?_⟩
    · rintro _ ⟨α, rfl⟩
      exact (isControlled_macrocubeCoarse_iff_of_nonempty hγ).mpr ⟨α, Subset.rfl⟩
    · rcases (isControlled_macrocubeCoarse_iff_of_nonempty hγ).mp hE with ⟨α, hα⟩
      exact ⟨macrocubeEntourage κ γ α, ⟨α, rfl⟩, hα⟩
    · rintro _ ⟨α, rfl⟩
      exact ⟨(isControlled_macrocubeCoarse_iff_of_nonempty hγ).mpr ⟨α, Subset.rfl⟩,
        macrocubeEntourage_equivalence κ γ α⟩
  · refine ⟨{SetRel.id}, ⟨fun _ hE ↦ ?_, fun E hE ↦ ?_⟩, fun _ hE ↦ ?_⟩
    · rw [mem_singleton_iff.mp hE]; exact isControlled_id
    · rcases isControlled_macrocubeCoarse_iff.mp hE with ⟨h1, _⟩ | ⟨_, hsub⟩
      · exact (hγ h1).elim
      · exact ⟨SetRel.id, mem_singleton _, hsub⟩
    · rw [mem_singleton_iff.mp hE]
      exact ⟨isControlled_id, ⟨fun _ ↦ rfl⟩, ⟨fun _ _ h ↦ h.symm⟩,
        ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩⟩

/-- Every macrocube `(Macrocube κ γ, macrocubeCoarse κ γ)` is an ordinal coarse space. -/
theorem isOrdinalCoarse_macrocubeCoarse (κ γ : Cardinal.{u}) :
    @IsOrdinalCoarse (Macrocube κ γ) (macrocubeCoarse κ γ) := by
  let _ : CoarseSpace (Macrocube κ γ) := macrocubeCoarse κ γ
  refine (@isOrdinalCoarse_iff_exists_linear_isBase (Macrocube κ γ) _).mpr ?_
  by_cases hγ : Nonempty γ.ord.ToType
  · refine ⟨Set.range (macrocubeEntourage κ γ), ⟨?_, fun E hE ↦ ?_⟩, ?_⟩
    · rintro _ ⟨α, rfl⟩
      exact (isControlled_macrocubeCoarse_iff_of_nonempty hγ).mpr ⟨α, Subset.rfl⟩
    · rcases (isControlled_macrocubeCoarse_iff_of_nonempty hγ).mp hE with ⟨α, hα⟩
      exact ⟨macrocubeEntourage κ γ α, ⟨α, rfl⟩, hα⟩
    · rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩
      rcases le_total α₁ α₂ with h₁₂ | h₂₁
      · exact Or.inl (macrocubeEntourage_mono h₁₂)
      · exact Or.inr (macrocubeEntourage_mono h₂₁)
  · refine ⟨{SetRel.id}, ⟨fun _ hE ↦ ?_, fun E hE ↦ ?_⟩, ?_⟩
    · rw [mem_singleton_iff.mp hE]; exact isControlled_id
    · rcases isControlled_macrocubeCoarse_iff.mp hE with ⟨h1, _⟩ | ⟨_, hsub⟩
      · exact (hγ h1).elim
      · exact ⟨SetRel.id, mem_singleton _, hsub⟩
    · rintro _ h₁ _ h₂
      rw [mem_singleton_iff.mp h₁, mem_singleton_iff.mp h₂]
      exact Or.inl Subset.rfl

/-- The colexicographic well-order on `Macrocube κ γ` is compatible with `macrocubeCoarse κ γ`. -/
theorem isCompatibleOrder_macrocubeCoarse (κ γ : Cardinal.{u}) :
    @IsCompatibleOrder (Macrocube κ γ) (macrocubeCoarse κ γ) _ := by
  let _ : CoarseSpace (Macrocube κ γ) := macrocubeCoarse κ γ
  refine @IsCompatibleOrder.mk (Macrocube κ γ) (macrocubeCoarse κ γ) _ fun E hE ↦ ?_
  by_cases hγ : Nonempty γ.ord.ToType
  · rcases (isControlled_macrocubeCoarse_iff_of_nonempty hγ).mp hE with ⟨α, hEα⟩
    refine ⟨macrocubeEntourage κ γ α,
      (isControlled_macrocubeCoarse_iff_of_nonempty hγ).mpr ⟨α, Subset.rfl⟩,
      hEα, fun x y hyF ↦ ?_⟩
    have hnot : ¬ ∀ β : γ.ord.ToType, α < β → x.toFun β = y.toFun β := fun h ↦
      hyF ⟨x, mem_singleton x, h⟩
    have hlt_side : ∀ {x' : Macrocube κ γ}, (x, x') ∈ E →
        (x < y → x' < y) ∧ (y < x → y < x') := by
      intro x' hxx'
      refine ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩
      · rcases macrocube_lt_iff.mp hxy with ⟨i, hij, hi⟩
        have hiα : α < i := by
          by_contra! hi_le
          exact hnot fun β hβ ↦ hij β (hi_le.trans_lt hβ)
        refine macrocube_lt_iff.mpr ⟨i, fun j hj ↦ ?_, ?_⟩
        · exact (hEα hxx' j (hiα.trans hj)).symm.trans (hij j hj)
        · exact (hEα hxx' i hiα).symm ▸ hi
      · rcases macrocube_lt_iff.mp hyx with ⟨i, hij, hi⟩
        have hiα : α < i := by
          by_contra! hi_le
          exact hnot fun β hβ ↦ (hij β (hi_le.trans_lt hβ)).symm
        refine macrocube_lt_iff.mpr ⟨i, fun j hj ↦ ?_, ?_⟩
        · exact (hij j hj).trans (hEα hxx' j (hiα.trans hj))
        · exact (hEα hxx' i hiα).symm ▸ hi
    refine ⟨fun hxy x' ⟨_, hz, hzx'⟩ ↦ ?_, fun hyx x' ⟨_, hz, hzx'⟩ ↦ ?_⟩
    · rw [mem_singleton_iff.mp hz] at hzx'
      exact (hlt_side hzx').1 hxy
    · rw [mem_singleton_iff.mp hz] at hzx'
      exact (hlt_side hzx').2 hyx
  · have hEsub : E ⊆ SetRel.id := by
      rcases isControlled_macrocubeCoarse_iff.mp hE with ⟨h1, _⟩ | ⟨_, hsub⟩
      · exact (hγ h1).elim
      · exact hsub
    refine ⟨SetRel.id, isControlled_id, hEsub, fun x y _ ↦ ?_⟩
    have hsub : Subsingleton (Macrocube κ γ) :=
      ⟨fun a b ↦ Macrocube.ext fun i ↦ (hγ ⟨i⟩).elim⟩
    exact ⟨fun hxy ↦ absurd hxy (by rw [Subsingleton.elim x y]; exact lt_irrefl y),
      fun hyx ↦ absurd hyx (by rw [Subsingleton.elim x y]; exact lt_irrefl y)⟩

end Macrocube

section MacrocubeLitNote

private noncomputable def ordOne (o : Ordinal.{u}) (h : 1 < o) : o.ToType :=
  Ordinal.ToType.mk ⟨1, h⟩

private lemma two_ord_eq : (2 : Cardinal.{0}).ord = 2 := by simp

private lemma zero_lt_two_ord : (0 : Ordinal.{0}) < (2 : Cardinal.{0}).ord := by
  rw [two_ord_eq]; exact zero_lt_two

private lemma one_lt_two_ord : (1 : Ordinal.{0}) < (2 : Cardinal.{0}).ord := by
  rw [two_ord_eq]; exact one_lt_two

private lemma ordZero_lt_ordOne {o : Ordinal.{u}} (h0 : 0 < o) (h1 : 1 < o) :
    ordZero o h0 < ordOne o h1 := by
  change Ordinal.ToType.mk ⟨0, h0⟩ < Ordinal.ToType.mk ⟨1, h1⟩
  rw [Ordinal.ToType.mk.lt_iff_lt]
  exact (zero_lt_one : (0 : Ordinal.{u}) < 1)

/-- Literal macrocube entourage $K_\alpha^{\mathrm{lit}} = \{(x, y) \mid \forall \beta \le \alpha,\
x_\beta = y_\beta\}$ on `Macrocube κ γ`. -/
def macrocubeLitEntourage (κ γ : Cardinal.{u}) (α : γ.ord.ToType) :
    SetRel (Macrocube κ γ) (Macrocube κ γ) :=
  {p : Macrocube κ γ × Macrocube κ γ | ∀ β : γ.ord.ToType, β ≤ α → p.1.toFun β = p.2.toFun β}

/-- Coarse structure generated by the literal family `{macrocubeLitEntourage κ γ α | α}`. -/
@[instance_reducible] def macrocubeLitCoarse (κ γ : Cardinal.{u}) : CoarseSpace (Macrocube κ γ) :=
  generateFrom (Set.range (macrocubeLitEntourage κ γ))

private lemma macrocubeLitEntourage_subset_zero {κ γ : Cardinal.{u}} (hγ : 0 < γ.ord)
    (α : γ.ord.ToType) :
    macrocubeLitEntourage κ γ α ⊆ macrocubeLitEntourage κ γ (ordZero γ.ord hγ) :=
  fun _ hp β hβ ↦ hp β (hβ.trans (ordZero_le hγ α))

private lemma isControlled_macrocubeLitCoarse_subset_zero {κ γ : Cardinal.{u}} (hγ : 0 < γ.ord)
    {E : SetRel (Macrocube κ γ) (Macrocube κ γ)}
    (hE : @IsControlled (Macrocube κ γ) (macrocubeLitCoarse κ γ) E) :
    E ⊆ macrocubeLitEntourage κ γ (ordZero γ.ord hγ) := by
  let K₀ := macrocubeLitEntourage κ γ (ordZero γ.ord hγ)
  have hne : (Set.range (macrocubeLitEntourage κ γ)).Nonempty :=
    ⟨K₀, ⟨ordZero γ.ord hγ, rfl⟩⟩
  have hdir : DirectedOn (· ⊆ ·) (Set.range (macrocubeLitEntourage κ γ)) := by
    rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩
    exact ⟨K₀, ⟨ordZero γ.ord hγ, rfl⟩,
      macrocubeLitEntourage_subset_zero hγ α₁, macrocubeLitEntourage_subset_zero hγ α₂⟩
  have heq : ∀ F ∈ Set.range (macrocubeLitEntourage κ γ),
      F.IsRefl ∧ F.IsSymm ∧ F.IsTrans := by
    rintro _ ⟨α, rfl⟩
    exact ⟨⟨fun _ _ _ ↦ rfl⟩, ⟨fun _ _ h β hβ ↦ (h β hβ).symm⟩,
      ⟨fun _ _ _ h₁ h₂ β hβ ↦ (h₁ β hβ).trans (h₂ β hβ)⟩⟩
  rw [macrocubeLitCoarse, generateFrom_eq_of_isCellular_directed hne hdir heq] at hE
  rcases hE with ⟨_, ⟨α, rfl⟩, hEα⟩
  exact hEα.trans (macrocubeLitEntourage_subset_zero hγ α)

/-- With the inequality $\beta \le \alpha$ in $K_\alpha^{\mathrm{lit}}$, the macrocube
`(Macrocube 2 2, macrocubeLitCoarse 2 2)` is not coarsely connected. -/
theorem not_isConnected_macrocubeLitCoarse_two_two :
    ¬ @IsConnected (Macrocube.{0} 2 2) (macrocubeLitCoarse 2 2) := by
  intro hconn
  let i₀ : (2 : Cardinal.{0}).ord.ToType := ordZero (2 : Cardinal.{0}).ord zero_lt_two_ord
  let v₁ : (2 : Cardinal.{0}).ord.ToType := ordOne (2 : Cardinal.{0}).ord one_lt_two_ord
  let x : Macrocube.{0} 2 2 := Macrocube.zero 2 2 zero_lt_two_ord
  let y : Macrocube.{0} 2 2 := Macrocube.single zero_lt_two_ord i₀ v₁
  have hctrl : @IsControlled (Macrocube.{0} 2 2) (macrocubeLitCoarse 2 2) {(x, y)} :=
    @IsConnected.isControlled_pair (Macrocube.{0} 2 2) (macrocubeLitCoarse 2 2) hconn x y
  have hK₀ :=
    isControlled_macrocubeLitCoarse_subset_zero zero_lt_two_ord hctrl (mem_singleton (x, y))
  have heq : x.toFun i₀ = y.toFun i₀ := hK₀ i₀ le_rfl
  simp only [x, y, Macrocube.toFun_zero, Macrocube.toFun_single_self] at heq
  exact (ordZero_lt_ordOne zero_lt_two_ord one_lt_two_ord).ne heq

/-- With the inequality $\beta \le \alpha$ in $K_\alpha^{\mathrm{lit}}$, the colexicographic order
on `Macrocube 2 2` is not compatible with `macrocubeLitCoarse 2 2`. -/
theorem not_isCompatibleOrder_macrocubeLitCoarse_two_two :
    ¬ @IsCompatibleOrder (Macrocube.{0} 2 2) (macrocubeLitCoarse 2 2) _ := by
  intro hcomp
  let _ : CoarseSpace (Macrocube.{0} 2 2) := macrocubeLitCoarse 2 2
  let i₀ : (2 : Cardinal.{0}).ord.ToType := ordZero (2 : Cardinal.{0}).ord zero_lt_two_ord
  let i₁ : (2 : Cardinal.{0}).ord.ToType := ordOne (2 : Cardinal.{0}).ord one_lt_two_ord
  let v₁ : (2 : Cardinal.{0}).ord.ToType := ordOne (2 : Cardinal.{0}).ord one_lt_two_ord
  have hi₀₁ : i₀ < i₁ := ordZero_lt_ordOne zero_lt_two_ord one_lt_two_ord
  have hv₀₁ : ordZero (2 : Cardinal.{0}).ord zero_lt_two_ord < v₁ :=
    ordZero_lt_ordOne zero_lt_two_ord one_lt_two_ord
  let E := macrocubeLitEntourage 2 2 i₀
  have hE : @IsControlled (Macrocube.{0} 2 2) (macrocubeLitCoarse 2 2) E :=
    isControlled_generateFrom_of_mem ⟨i₀, rfl⟩
  rcases @IsCompatibleOrder.exists_superset (Macrocube.{0} 2 2) (macrocubeLitCoarse 2 2) _
    hcomp E hE with ⟨F, hF, _, hord⟩
  have hFK₀ := isControlled_macrocubeLitCoarse_subset_zero zero_lt_two_ord hF
  let x : Macrocube.{0} 2 2 := Macrocube.zero 2 2 zero_lt_two_ord
  let y : Macrocube.{0} 2 2 := Macrocube.single zero_lt_two_ord i₀ v₁
  let x' : Macrocube.{0} 2 2 := Macrocube.single zero_lt_two_ord i₁ v₁
  have hyF : y ∉ F.image {x} := fun ⟨_, hz, hzy⟩ ↦ by
    rw [mem_singleton_iff.mp hz] at hzy
    have heq : x.toFun i₀ = y.toFun i₀ := hFK₀ hzy i₀ le_rfl
    simp only [x, y, Macrocube.toFun_zero, Macrocube.toFun_single_self] at heq
    exact hv₀₁.ne heq
  have hxy : x < y := macrocube_lt_iff.mpr ⟨i₀, fun j hj ↦ by
    have hj_ne : j ≠ i₀ := hj.ne'
    simp only [x, y, Macrocube.toFun_zero, Macrocube.toFun_single_ne _ hj_ne],
    by simpa [x, y] using hv₀₁⟩
  have hx'E : x' ∈ E.image {x} := ⟨x, mem_singleton x, fun β hβ ↦ by
    have hβ_ne : β ≠ i₁ := (lt_of_le_of_lt hβ hi₀₁).ne
    simp only [x, x', Macrocube.toFun_zero, Macrocube.toFun_single_ne _ hβ_ne]⟩
  have hx'y : x' < y := (hord hyF).1 hxy x' hx'E
  have hyx' : y < x' := macrocube_lt_iff.mpr ⟨i₁, fun j hj ↦ by
    have hj₀ : j ≠ i₀ := (hi₀₁.trans hj).ne'
    have hj₁ : j ≠ i₁ := hj.ne'
    simp only [y, x', Macrocube.toFun_single_ne _ hj₀, Macrocube.toFun_single_ne _ hj₁],
    by simpa [y, x', hi₀₁.ne'] using hv₀₁⟩
  exact hx'y.not_gt hyx'

end MacrocubeLitNote

section EmbeddingAndTheorems

private lemma add_one_lt_ord_of_infinite {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    {o : Ordinal.{u}} (ho : o < c.ord) : 1 + o < c.ord := by
  rw [Cardinal.lt_ord] at ho ⊢
  rw [Ordinal.card_add, Ordinal.card_one]
  rcases lt_or_ge o.card ℵ₀ with hfin | hinf
  · exact (Cardinal.add_lt_aleph0 one_lt_aleph0 hfin).trans_le hc
  · rw [add_comm, Cardinal.add_eq_max hinf, max_eq_left (one_lt_aleph0.le.trans hinf)]
    exact ho

private lemma ord_one_add_inj {o₁ o₂ : Ordinal.{u}} (h : 1 + o₁ = 1 + o₂) : o₁ = o₂ := by
  rcases lt_trichotomy o₁ o₂ with hlt | heq | hgt
  · exact absurd h ((add_lt_add_iff_left (1 : Ordinal.{u})).mpr hlt).ne
  · exact heq
  · exact absurd h.symm ((add_lt_add_iff_left (1 : Ordinal.{u})).mpr hgt).ne

private noncomputable def ordSuccOfInf {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (v : c.ord.ToType) :
    c.ord.ToType :=
  Ordinal.ToType.mk ⟨1 + (Ordinal.ToType.mk.symm v : Ordinal.{u}),
    add_one_lt_ord_of_infinite hc (Ordinal.ToType.mk.symm v).2⟩

private lemma ordSuccOfInf_injective {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) :
    Function.Injective (ordSuccOfInf hc) := fun v₁ v₂ h ↦ by
  have h1 := congrArg (fun w ↦ (Ordinal.ToType.mk.symm w : Ordinal.{u})) h
  simp only [ordSuccOfInf, OrderIso.symm_apply_apply] at h1
  exact Ordinal.ToType.mk.symm.injective (Subtype.ext (ord_one_add_inj h1))

private lemma ordSuccOfInf_ne_zero {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hc0 : 0 < c.ord)
    (v : c.ord.ToType) : ordSuccOfInf hc v ≠ ordZero c.ord hc0 := fun h ↦ by
  have h1 := congrArg (fun w ↦ (Ordinal.ToType.mk.symm w : Ordinal.{u})) h
  simp only [ordSuccOfInf, OrderIso.symm_apply_apply, ordZero_symm] at h1
  have hpos : (0 : Ordinal.{u}) < 1 + (Ordinal.ToType.mk.symm v : Ordinal.{u}) :=
    lt_of_lt_of_le zero_lt_one le_self_add
  exact hpos.ne' h1

/-- Injective coarse embedding from any infinite connected coarse space admitting an ordinal-indexed
monotone cellular base `E : γ.ord.ToType → SetRel X X` (`0 < γ`) into `Macrocube (#X) γ`. -/
theorem exists_isCoarseEmbedding_macrocube_of_indexed_base {X : Type u} [CoarseSpace X]
    [IsConnected X] [Infinite X] {γ : Cardinal.{u}} (hγ : 0 < γ)
    (E : γ.ord.ToType → SetRel X X)
    (hE_mono : ∀ ⦃α β : γ.ord.ToType⦄, α ≤ β → E α ⊆ E β)
    (hE_cell : ∀ α : γ.ord.ToType, IsCellularEntourage (E α))
    (hE_base : IsBase (Set.range E)) :
    ∃ f : X → Macrocube (#X) γ, Function.Injective f ∧
      @IsCoarseEmbedding X (Macrocube (#X) γ) _ (macrocubeCoarse (#X) γ) f := by
  classical
  let _ : CoarseSpace (Macrocube (#X) γ) := macrocubeCoarse (#X) γ
  have hγ_ord : 0 < γ.ord := by rw [Cardinal.lt_ord, card_zero]; exact hγ
  have hκ_inf : ℵ₀ ≤ #X := Cardinal.aleph0_le_mk_iff.mpr inferInstance
  have hκ_pos : 0 < (#X).ord := by
    rw [Cardinal.lt_ord, card_zero]; exact aleph0_pos.trans_le hκ_inf
  obtain ⟨loX, wfX, hordX⟩ := Cardinal.exists_ord_eq_type_lt X
  have heq_type : Ordinal.type (· < · : X → X → Prop) =
      Ordinal.type (· < · : (#X).ord.ToType → (#X).ord.ToType → Prop) :=
    hordX.symm.trans (Ordinal.type_toType (#X).ord).symm
  let rIso : ((· < · : X → X → Prop) ≃r (· < · : (#X).ord.ToType → (#X).ord.ToType → Prop)) :=
    Classical.choice (Ordinal.type_eq.mp heq_type)
  let rank : X ≃o (#X).ord.ToType := OrderIso.ofRelIsoLT rIso
  let rep : γ.ord.ToType → X → X := fun α x ↦
    wfX.min {y : X | (x, y) ∈ E α} ⟨x, (hE_cell α).isRefl.refl x⟩
  have hrep_mem : ∀ α x, (x, rep α x) ∈ E α := fun α x ↦
    wfX.min_mem {y : X | (x, y) ∈ E α} ⟨x, (hE_cell α).isRefl.refl x⟩
  have hrep_le : ∀ {α x y}, (x, y) ∈ E α → rep α x ≤ y := fun {α x y} hxy ↦
    @le_of_not_gt X loX _ _ (wfX.not_lt_min {z : X | (x, z) ∈ E α} hxy)
  have hrep_eq_of_mem : ∀ {α x y}, (x, y) ∈ E α → rep α x = rep α y := fun {α x y} hxy ↦ by
    refine @le_antisymm X loX.toPartialOrder _ _ (hrep_le ?_) (hrep_le ?_)
    · exact (hE_cell α).isTrans.trans _ _ _ hxy (hrep_mem α y)
    · exact (hE_cell α).isTrans.trans _ _ _ ((hE_cell α).isSymm.symm _ _ hxy) (hrep_mem α x)
  have hrep_anti : ∀ {α β : γ.ord.ToType}, α ≤ β → ∀ x : X, rep β x ≤ rep α x :=
    fun {α β} hαβ x ↦ hrep_le (hE_mono hαβ (hrep_mem α x))
  let relLt : γ.ord.ToType → SetRel X X := fun α ↦
    SetRel.id ∪ ⋃ ξ : {ξ : γ.ord.ToType // ξ < α}, E ξ.1
  have hrelLt_eqv : ∀ α, (relLt α).IsRefl ∧ (relLt α).IsSymm ∧ (relLt α).IsTrans := fun α ↦ by
    refine ⟨⟨fun x ↦ Or.inl rfl⟩, ⟨fun x y hxy ↦ ?_⟩, ⟨fun x y z hxy hyz ↦ ?_⟩⟩
    · rcases hxy with hid | hU
      · exact Or.inl hid.symm
      · rcases mem_iUnion.mp hU with ⟨⟨ξ, hξ⟩, hξxy⟩
        exact Or.inr (mem_iUnion.mpr ⟨⟨ξ, hξ⟩, (hE_cell ξ).isSymm.symm _ _ hξxy⟩)
    · rcases hxy with hid₁ | hU₁ <;> rcases hyz with hid₂ | hU₂
      · exact Or.inl (hid₁.trans hid₂)
      · rw [SetRel.mem_id.mp hid₁]; exact Or.inr hU₂
      · rw [← SetRel.mem_id.mp hid₂]; exact Or.inr hU₁
      · rcases mem_iUnion.mp hU₁ with ⟨⟨ξ₁, hξ₁⟩, h₁⟩
        rcases mem_iUnion.mp hU₂ with ⟨⟨ξ₂, hξ₂⟩, h₂⟩
        refine Or.inr (mem_iUnion.mpr ⟨⟨max ξ₁ ξ₂, max_lt hξ₁ hξ₂⟩, ?_⟩)
        exact (hE_cell (max ξ₁ ξ₂)).isTrans.trans _ _ _
          (hE_mono (le_max_left ξ₁ ξ₂) h₁) (hE_mono (le_max_right ξ₁ ξ₂) h₂)
  let repLt : γ.ord.ToType → X → X := fun α x ↦
    wfX.min {y : X | (x, y) ∈ relLt α} ⟨x, (hrelLt_eqv α).1.refl x⟩
  have hrepLt_mem : ∀ α x, (x, repLt α x) ∈ relLt α := fun α x ↦
    wfX.min_mem {y : X | (x, y) ∈ relLt α} ⟨x, (hrelLt_eqv α).1.refl x⟩
  have hrepLt_le : ∀ {α x y}, (x, y) ∈ relLt α → repLt α x ≤ y := fun {α x y} hxy ↦
    @le_of_not_gt X loX _ _ (wfX.not_lt_min {z : X | (x, z) ∈ relLt α} hxy)
  have hrepLt_eq_of_mem : ∀ {α x y}, (x, y) ∈ relLt α → repLt α x = repLt α y :=
    fun {α x y} hxy ↦ by
      refine @le_antisymm X loX.toPartialOrder _ _ (hrepLt_le ?_) (hrepLt_le ?_)
      · exact (hrelLt_eqv α).2.2.trans _ _ _ hxy (hrepLt_mem α y)
      · exact (hrelLt_eqv α).2.2.trans _ _ _ ((hrelLt_eqv α).2.1.symm _ _ hxy) (hrepLt_mem α x)
  have hrepLt_eq_iff : ∀ α x y, repLt α x = repLt α y ↔ (x, y) ∈ relLt α := fun α x y ↦
    ⟨fun h ↦ (hrelLt_eqv α).2.2.trans _ _ _ (hrepLt_mem α x)
      ((hrelLt_eqv α).2.1.symm _ _ (h ▸ hrepLt_mem α y)), hrepLt_eq_of_mem⟩
  let isMinJump : X → γ.ord.ToType → Prop := fun x α ↦ ∀ ξ : γ.ord.ToType, ξ < α → rep α x < rep ξ x
  have hjump_fin : ∀ x : X, {α : γ.ord.ToType | isMinJump x α}.Finite := fun x ↦ by
    let S : Set γ.ord.ToType := {α | isMinJump x α}
    by_contra hinf
    have hS : S.Infinite := hinf
    let T : Set γ.ord.ToType := {a ∈ S | (S ∩ Set.Iio a).Finite}
    have hm_mem : wellFounded_lt.min S hS.nonempty ∈ T := by
      refine ⟨wellFounded_lt.min_mem S hS.nonempty, ?_⟩
      have hemp : S ∩ Set.Iio (wellFounded_lt.min S hS.nonempty) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzS, hzlt⟩ ↦
          wellFounded_lt.not_lt_min S hzS hzlt
      rw [hemp]
      exact Set.finite_empty
    have hnext : ∀ a : T, ∃ b : T, a.1 < b.1 := fun a ↦ by
      have hIic_fin : (S ∩ Set.Iic a.1).Finite := by
        have hsub : S ∩ Set.Iic a.1 ⊆ insert a.1 (S ∩ Set.Iio a.1) := fun z ⟨hzS, hzle⟩ ↦ by
          rcases eq_or_lt_of_le (show z ≤ a.1 from hzle) with rfl | hlt
          · exact mem_insert _ _
          · exact mem_insert_of_mem _ ⟨hzS, hlt⟩
        exact (a.2.2.insert a.1).subset hsub
      have hrem_ne : {b ∈ S | a.1 < b}.Nonempty := by
        obtain ⟨b, hbS, hba⟩ := (hS.sdiff hIic_fin).nonempty
        refine ⟨b, hbS, lt_of_not_ge fun hle ↦ hba ⟨hbS, hle⟩⟩
      let b := wellFounded_lt.min {b ∈ S | a.1 < b} hrem_ne
      have hb_spec := wellFounded_lt.min_mem {b ∈ S | a.1 < b} hrem_ne
      have hb_sub : S ∩ Set.Iio b ⊆ S ∩ Set.Iic a.1 := fun z ⟨hzS, hzb⟩ ↦ ⟨hzS,
        le_of_not_gt fun haz ↦ wellFounded_lt.not_lt_min {b ∈ S | a.1 < b} ⟨hzS, haz⟩ hzb⟩
      exact ⟨⟨b, hb_spec.1, hIic_fin.subset hb_sub⟩, hb_spec.2⟩
    let step : T → T := fun a ↦ Classical.choose (hnext a)
    have hstep : ∀ a : T, a.1 < (step a).1 := fun a ↦ Classical.choose_spec (hnext a)
    let s : ℕ → T := Nat.rec ⟨wellFounded_lt.min S hS.nonempty, hm_mem⟩ (fun _ a ↦ step a)
    have hs_mono : StrictMono (fun n : ℕ ↦ (s n).1) :=
      strictMono_nat_of_lt_succ fun n ↦ hstep (s n)
    let R : Set X := Set.range fun n : ℕ ↦ rep (s n).1 x
    let xm : X := wfX.min R ⟨rep (s 0).1 x, 0, rfl⟩
    obtain ⟨n, hn⟩ := wfX.min_mem R ⟨rep (s 0).1 x, 0, rfl⟩
    have hxm : rep (s n).1 x = xm := hn
    have hdec : rep (s (n + 1)).1 x < xm := by
      rw [← hxm]
      exact (s (n + 1)).2.1 (s n).1 (hs_mono (Nat.lt_succ_self n))
    exact wfX.not_lt_min R ⟨n + 1, rfl⟩ hdec
  have hrelLt_sub : ∀ α : γ.ord.ToType, relLt α ⊆ E α := fun α p hp ↦ by
    rcases hp with hid | hU
    · exact @SetRel.id_subset X (E α) (hE_cell α).isRefl p hid
    · rcases mem_iUnion.mp hU with ⟨⟨ξ, hξ⟩, hξp⟩
      exact hE_mono hξ.le hξp
  have hrep_le_repLt : ∀ (α : γ.ord.ToType) (x : X), rep α x ≤ repLt α x := fun α x ↦
    hrep_le (hrelLt_sub α (hrepLt_mem α x))
  let fFun : X → γ.ord.ToType → (#X).ord.ToType := fun x α ↦
    if rep α x < repLt α x then ordSuccOfInf hκ_inf (rank (repLt α x)) else ordZero (#X).ord hκ_pos
  have hf_fin : ∀ x : X,
      {α : γ.ord.ToType | ∃ h : 0 < (#X).ord, fFun x α ≠ ordZero (#X).ord h}.Finite :=
    fun x ↦ (hjump_fin x).subset fun α ⟨_, hne⟩ ↦ by
      have hlt : rep α x < repLt α x := by
        by_contra! hle
        have heq : rep α x = repLt α x := le_antisymm (hrep_le_repLt α x) hle
        apply hne
        dsimp only [fFun]
        exact ite_eq_right_iff.mpr fun h ↦ absurd heq h.ne
      intro ξ hξ
      have hξ_mem : (x, rep ξ x) ∈ relLt α :=
        Or.inr (mem_iUnion.mpr ⟨⟨ξ, hξ⟩, hrep_mem ξ x⟩)
      exact lt_of_lt_of_le hlt (hrepLt_le hξ_mem)
  let f : X → Macrocube (#X) γ := fun x ↦
    { toFun := fFun x
      finite_support := hf_fin x }
  have hcompat_pair : ∀ (α : γ.ord.ToType) {x y : X}, (x, y) ∈ E α →
      (f x, f y) ∈ macrocubeEntourage (#X) γ α := by
    intro α x y hxy β hαβ
    have hxyβ : (x, y) ∈ E β := hE_mono hαβ.le hxy
    have hxyLt : (x, y) ∈ relLt β := Or.inr (mem_iUnion.mpr ⟨⟨α, hαβ⟩, hxy⟩)
    have hrep_eq : rep β x = rep β y := hrep_eq_of_mem hxyβ
    have hrepLt_eq : repLt β x = repLt β y := hrepLt_eq_of_mem hxyLt
    change fFun x β = fFun y β
    dsimp only [fFun]
    rw [hrep_eq, hrepLt_eq]
  have hsep : ∀ (x y : X) (β₀ : γ.ord.ToType), (x, y) ∈ E β₀ → (x, y) ∉ relLt β₀ →
      (f x).toFun β₀ ≠ (f y).toFun β₀ := by
    intro x y β₀ hxy hnotLt
    have hrep_eq : rep β₀ x = rep β₀ y := hrep_eq_of_mem hxy
    have hrepLt_ne : repLt β₀ x ≠ repLt β₀ y := fun heq ↦
      hnotLt ((hrepLt_eq_iff β₀ x y).mp heq)
    change fFun x β₀ ≠ fFun y β₀
    dsimp only [fFun]
    split_ifs with hx_lt hy_lt hy_lt
    · intro hval
      exact hrepLt_ne (rank.injective (ordSuccOfInf_injective hκ_inf hval))
    · exact ordSuccOfInf_ne_zero hκ_inf hκ_pos _
    · exact (ordSuccOfInf_ne_zero hκ_inf hκ_pos _).symm
    · have hx_eq : rep β₀ x = repLt β₀ x := le_antisymm (hrep_le_repLt β₀ x) (not_lt.mp hx_lt)
      have hy_eq : rep β₀ y = repLt β₀ y := le_antisymm (hrep_le_repLt β₀ y) (not_lt.mp hy_lt)
      exact absurd (hx_eq.symm.trans (hrep_eq.trans hy_eq)) hrepLt_ne
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hconn_xy : IsControlled {(x, y)} := IsConnected.isControlled_pair x y
    rcases hE_base.exists_subset hconn_xy with ⟨_, ⟨β, rfl⟩, hsub⟩
    have hS_ne : {β : γ.ord.ToType | (x, y) ∈ E β}.Nonempty := ⟨β, hsub (mem_singleton (x, y))⟩
    let β₀ : γ.ord.ToType := wellFounded_lt.min {β | (x, y) ∈ E β} hS_ne
    have hβ₀_mem : (x, y) ∈ E β₀ := wellFounded_lt.min_mem {β | (x, y) ∈ E β} hS_ne
    have hβ₀_notLt : (x, y) ∉ relLt β₀ := by
      rintro (hid | hU)
      · exact hne (SetRel.mem_id.mp hid)
      · rcases mem_iUnion.mp hU with ⟨⟨ξ, hξ⟩, hξxy⟩
        exact wellFounded_lt.not_lt_min {β | (x, y) ∈ E β} hξxy hξ
    exact hsep x y β₀ hβ₀_mem hβ₀_notLt (congrArg (fun z ↦ z.toFun β₀) hxy)
  have hγ_ne : Nonempty γ.ord.ToType := ⟨ordZero γ.ord hγ_ord⟩
  refine ⟨f, hf_inj, fun R hR ↦ ?_, fun F hF ↦ ?_⟩
  · rcases hE_base.exists_subset hR with ⟨_, ⟨α, rfl⟩, hRα⟩
    refine (isControlled_macrocubeCoarse_iff_of_nonempty hγ_ne).mpr ⟨α, ?_⟩
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    exact hcompat_pair α (hRα hxy)
  · rcases (isControlled_macrocubeCoarse_iff_of_nonempty hγ_ne).mp hF with ⟨α, hFα⟩
    refine (hE_cell α).isControlled.mono fun ⟨x, y⟩ hxy ↦ ?_
    by_contra hnot
    have hconn_xy : IsControlled {(x, y)} := IsConnected.isControlled_pair x y
    rcases hE_base.exists_subset hconn_xy with ⟨_, ⟨β, rfl⟩, hsub⟩
    have hS_ne : {β : γ.ord.ToType | (x, y) ∈ E β}.Nonempty := ⟨β, hsub (mem_singleton (x, y))⟩
    let β₀ : γ.ord.ToType := wellFounded_lt.min {β | (x, y) ∈ E β} hS_ne
    have hβ₀_mem : (x, y) ∈ E β₀ := wellFounded_lt.min_mem {β | (x, y) ∈ E β} hS_ne
    have hα_lt_β₀ : α < β₀ := lt_of_not_ge fun hle ↦ hnot (hE_mono hle hβ₀_mem)
    have hβ₀_notLt : (x, y) ∉ relLt β₀ := by
      rintro (hid | hU)
      · exact hnot (@SetRel.id_subset X (E α) (hE_cell α).isRefl (x, y) hid)
      · rcases mem_iUnion.mp hU with ⟨⟨ξ, hξ⟩, hξxy⟩
        exact wellFounded_lt.not_lt_min {β | (x, y) ∈ E β} hξxy hξ
    exact hsep x y β₀ hβ₀_mem hβ₀_notLt (hFα hxy β₀ hα_lt_β₀)

/-- Every cellular ordinal coarse space `X` admits an injective coarse embedding into a macrocube
`Macrocube (#X) γ` (with `γ = 1` when `X` is finite and `γ = cof ℬ` for a well-ordered cellular
base `ℬ` when `X` is infinite). -/
theorem exists_isCoarseEmbedding_macrocube {X : Type u} [CoarseSpace X]
    (hcell : IsCellularCoarse X) (hord : IsOrdinalCoarse X) :
    ∃ (γ : Cardinal.{u}) (f : X → Macrocube (#X) γ),
      Function.Injective f ∧
        @IsCoarseEmbedding X (Macrocube (#X) γ) _ (macrocubeCoarse (#X) γ) f := by
  classical
  have hconn : IsConnected X := hcell.isConnected
  by_cases hfin : Finite X
  · by_cases hne : Nonempty X
    · refine ⟨1, ?_⟩
      have hκ_pos : 0 < (#X).ord := by
        rw [Cardinal.ord_pos]
        exact pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero X)
      have h1_pos : (0 : Ordinal.{u}) < (1 : Cardinal.{u}).ord := by simp
      have heq : #X = #((#X).ord.ToType) := by rw [Cardinal.mk_toType, Cardinal.card_ord]
      let e : X ≃ (#X).ord.ToType := Classical.choice (Cardinal.eq.mp heq)
      let i₀ : (1 : Cardinal.{u}).ord.ToType := ordZero (1 : Cardinal.{u}).ord h1_pos
      let f : X → Macrocube (#X) 1 := fun x ↦ Macrocube.single hκ_pos i₀ (e x)
      have hf_inj : Function.Injective f := fun x y hxy ↦ by
        have h1 : (f x).toFun i₀ = (f y).toFun i₀ := congrArg (fun z ↦ z.toFun i₀) hxy
        simp only [f, Macrocube.toFun_single_self] at h1
        exact e.injective h1
      have h1_sub : Subsingleton ((1 : Cardinal.{u}).ord.ToType) := ⟨fun a b ↦ by
        have ha : (Ordinal.ToType.mk.symm a : Ordinal.{u}) < 1 := by
          simpa using (Ordinal.ToType.mk.symm a).2
        have hb : (Ordinal.ToType.mk.symm b : Ordinal.{u}) < 1 := by
          simpa using (Ordinal.ToType.mk.symm b).2
        exact Ordinal.ToType.mk.symm.injective (Subtype.ext
          ((Order.lt_one_iff.mp ha).trans (Order.lt_one_iff.mp hb).symm))⟩
      have hK_univ : macrocubeEntourage (#X) 1 i₀ = Set.univ := by
        ext ⟨a, b⟩
        refine ⟨fun _ ↦ trivial, fun _ β hβ ↦ absurd (Subsingleton.elim i₀ β) hβ.ne⟩
      refine ⟨f, hf_inj, fun R _ ↦ ?_, fun _ _ ↦ ?_⟩
      · refine (@isControlled_macrocubeCoarse_iff_of_nonempty (#X) 1 ⟨i₀⟩ _).mpr
          ⟨i₀, hK_univ ▸ subset_univ _⟩
      · exact (Set.finite_univ : (Set.univ : SetRel X X).Finite).isControlled.mono
          (subset_univ _)
    · have hemp : IsEmpty X := not_nonempty_iff.mp hne
      let _ : CoarseSpace (Macrocube (#X) 0) := macrocubeCoarse (#X) 0
      exact ⟨0, fun x ↦ (hemp.false x).elim, fun x ↦ (hemp.false x).elim,
        ⟨fun _ _ ↦ isControlled_id.mono (by rintro _ ⟨⟨x, _⟩, _⟩; exact (hemp.false x).elim),
          fun _ _ ↦ isControlled_id.mono (fun ⟨x, _⟩ _ ↦ (hemp.false x).elim)⟩⟩
  · have hinf : Infinite X := not_finite_iff_infinite.mp hfin
    obtain ⟨ℬ, hℬ_base, hℬ_cell, hℬ_lin, hℬ_wf⟩ := exists_wellOrdered_cellular_isBase hcell hord
    let loℬ : LinearOrder ℬ :=
      { le := fun A B ↦ A.1 ⊆ B.1
        le_refl := fun _ ↦ Subset.rfl
        le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
        le_antisymm := fun _ _ h₁ h₂ ↦ Subtype.ext (Subset.antisymm h₁ h₂)
        le_total := fun A B ↦ hℬ_lin A.1 A.2 B.1 B.2
        lt := fun A B ↦ A.1 ⊂ B.1
        lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
        toDecidableLE := Classical.decRel _
        toDecidableEq := Classical.decEq _
        toDecidableLT := Classical.decRel _ }
    let wfℬ : WellFoundedLT ℬ := hℬ_wf
    have hℬ_ne : Nonempty ℬ := hℬ_base.nonempty.to_subtype
    obtain ⟨S, hScof, hStype⟩ := Ordinal.exists_ord_cof_eq ℬ
    let γ : Cardinal.{u} := Order.cof ℬ
    have hγ_pos : 0 < γ := pos_iff_ne_zero.mpr Order.cof_ne_zero
    have heq_type : Ordinal.type (· < · : γ.ord.ToType → γ.ord.ToType → Prop) =
        Ordinal.type (· < · : S → S → Prop) :=
      (Ordinal.type_toType γ.ord).trans hStype.symm
    let e : γ.ord.ToType ≃o S :=
      OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp heq_type))
    let E : γ.ord.ToType → SetRel X X := fun α ↦ (e α).1.1
    have hE_mono : ∀ ⦃α β : γ.ord.ToType⦄, α ≤ β → E α ⊆ E β := fun α β hαβ ↦ e.monotone hαβ
    have hE_cell : ∀ α : γ.ord.ToType, IsCellularEntourage (E α) := fun α ↦
      hℬ_cell _ (e α).1.2
    have hE_base : IsBase (Set.range E) := by
      refine ⟨?_, fun R hR ↦ ?_⟩
      · rintro _ ⟨α, rfl⟩; exact hℬ_base.isControlled (e α).1.2
      · rcases hℬ_base.exists_subset hR with ⟨F, hFℬ, hRF⟩
        rcases hScof ⟨F, hFℬ⟩ with ⟨G, hGS, hFG⟩
        have hFG' : F ⊆ G.1 := hFG
        have heq_e : e (e.symm ⟨G, hGS⟩) = ⟨G, hGS⟩ := e.apply_symm_apply ⟨G, hGS⟩
        exact ⟨E (e.symm ⟨G, hGS⟩), ⟨_, rfl⟩,
          hRF.trans (hFG'.trans (congrArg (fun z : S ↦ z.1.1) heq_e).symm.subset)⟩
    obtain ⟨f, hf_inj, hf_emb⟩ :=
      exists_isCoarseEmbedding_macrocube_of_indexed_base hγ_pos E hE_mono hE_cell hE_base
    exact ⟨γ, f, hf_inj, hf_emb⟩

/-- Every injective coarse embedding is an asymorphism onto its image `Set.range f`. -/
theorem isAsymorphism_rangeFactorization_of_isCoarseEmbedding
    {X Y : Type*} [CoarseSpace X] [CoarseSpace Y] {f : X → Y}
    (hf_inj : Function.Injective f) (hf_emb : IsCoarseEmbedding f) :
    @IsAsymorphism X (Set.range f) _ Subtype.instCoarseSpace (Equiv.ofInjective f hf_inj) := by
  let _ : CoarseSpace (Set.range f) := Subtype.instCoarseSpace
  refine isAsymorphism_iff_isCoarseEmbedding.mpr (isCoarseEmbedding_iff_eq_comap.mpr ?_)
  rw [isCoarseEmbedding_iff_eq_comap.mp hf_emb]
  exact (CoarseSpace.comap_comp (f := ⇑(Equiv.ofInjective f hf_inj))
    (g := (Subtype.val : Set.range f → Y)) ‹CoarseSpace Y›).symm

/-- **Theorem 2**: Every cellular ordinal coarse space admits a well-ordering compatible with its
coarse structure. -/
theorem thm2_exists_compatible_wellOrder_of_cellular_ordinal (X : Type u) [CoarseSpace X]
    (hcell : IsCellularCoarse X) (hord : IsOrdinalCoarse X) :
    ∃ lo : LinearOrder X, @WellFoundedLT X lo.toLT ∧ @IsCompatibleOrder X _ lo := by
  obtain ⟨γ, f, hf_inj, hf_emb⟩ := exists_isCoarseEmbedding_macrocube hcell hord
  let lo : LinearOrder X := LinearOrder.lift' f hf_inj
  have hwf : @WellFoundedLT X lo.toLT :=
    InvImage.wf f (instWellFoundedLTMacrocube (#X) γ)
  have hmono : @StrictMono X (Macrocube (#X) γ) lo.toPreorder _ f := fun _ _ h ↦ h
  have hcomp : @IsCompatibleOrder X _ lo :=
    @IsCoarseEmbedding.isCompatibleOrder X (Macrocube (#X) γ) _ lo (macrocubeCoarse (#X) γ)
      (instLinearOrderMacrocube (#X) γ) (isCompatibleOrder_macrocubeCoarse (#X) γ) f hf_emb hmono
  exact ⟨lo, hwf, hcomp⟩

/-- **Theorem 3**: Every cellular ordinal coarse space admits a global selector. -/
theorem thm3_admitsGlobalSelector_of_cellular_ordinal {X : Type u} [CoarseSpace X]
    (hcell : IsCellularCoarse X) (hord : IsOrdinalCoarse X) :
    AdmitsGlobalSelector X := by
  obtain ⟨lo, hwf, hcomp⟩ := thm2_exists_compatible_wellOrder_of_cellular_ordinal X hcell hord
  exact @IsCompatibleOrder.admitsGlobalSelector X _ lo hwf hcomp

end EmbeddingAndTheorems

section CountableBaseNote

/-- Carrier $\mathbb{N} \times \omega_1$ of cardinality $\aleph_1$ used to refute the Section 3
claim (lines 493–494) that every cellular ordinal space embeds into
`(Macrocube |X| |X|, macrocubeCoarse |X| |X|)`. -/
abbrev CountableBaseSpace : Type := ℕ × (ℵ₁ : Cardinal.{0}).ord.ToType

/-- Countable-base equivalence entourage $E_n$ collapsing $[0, n] \times \omega_1$. -/
def cbEnt (n : ℕ) : SetRel CountableBaseSpace CountableBaseSpace :=
  {p : CountableBaseSpace × CountableBaseSpace |
    (p.1.1 ≤ n ∧ p.2.1 ≤ n) ∨ p.1 = p.2}

@[simp, grind =] theorem mem_cbEnt_iff {n : ℕ} {x y : CountableBaseSpace} :
    (x, y) ∈ cbEnt n ↔ (x.1 ≤ n ∧ y.1 ≤ n) ∨ x = y := Iff.rfl

private lemma cbEnt_equivalence (n : ℕ) :
    (cbEnt n).IsRefl ∧ (cbEnt n).IsSymm ∧ (cbEnt n).IsTrans := by
  refine ⟨⟨fun _ ↦ Or.inr rfl⟩, ⟨fun x y h ↦ ?_⟩, ⟨fun x y z h₁ h₂ ↦ ?_⟩⟩
  · rcases mem_cbEnt_iff.mp h with ⟨h₁, h₂⟩ | heq
    · exact Or.inl ⟨h₂, h₁⟩
    · exact Or.inr heq.symm
  · rcases mem_cbEnt_iff.mp h₁ with ⟨ha, hb⟩ | h₁eq
    · rcases mem_cbEnt_iff.mp h₂ with ⟨_, hc⟩ | h₂eq
      · exact Or.inl ⟨ha, hc⟩
      · exact Or.inl ⟨ha, h₂eq ▸ hb⟩
    · exact h₁eq ▸ h₂

private lemma cbEnt_mono {m n : ℕ} (hmn : m ≤ n) : cbEnt m ⊆ cbEnt n := by
  rintro ⟨x, y⟩ (⟨hx, hy⟩ | heq)
  · exact Or.inl ⟨hx.trans hmn, hy.trans hmn⟩
  · exact Or.inr heq

/-- The coarse structure on `CountableBaseSpace` generated by `{cbEnt n | n : ℕ}`. -/
@[instance_reducible] def countableBaseSpaceCoarse : CoarseSpace CountableBaseSpace :=
  generateFrom (Set.range cbEnt)

private lemma isControlled_countableBaseSpaceCoarse_iff
    {E : SetRel CountableBaseSpace CountableBaseSpace} :
    @IsControlled CountableBaseSpace countableBaseSpaceCoarse E ↔ ∃ n : ℕ, E ⊆ cbEnt n := by
  have hne : (Set.range cbEnt).Nonempty := ⟨cbEnt 0, 0, rfl⟩
  have hdir : DirectedOn (· ⊆ ·) (Set.range cbEnt) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨cbEnt (max m n), ⟨max m n, rfl⟩,
      cbEnt_mono (le_max_left m n), cbEnt_mono (le_max_right m n)⟩
  have heq : ∀ F ∈ Set.range cbEnt, F.IsRefl ∧ F.IsSymm ∧ F.IsTrans := by
    rintro _ ⟨n, rfl⟩; exact cbEnt_equivalence n
  rw [countableBaseSpaceCoarse, generateFrom_eq_of_isCellular_directed hne hdir heq]
  simp only [mem_range, exists_exists_eq_and]

/-- `countableBaseSpaceCoarse` is a cellular coarse space. -/
theorem isCellularCoarse_countableBaseSpaceCoarse :
    @IsCellularCoarse CountableBaseSpace countableBaseSpaceCoarse := by
  let _ : CoarseSpace CountableBaseSpace := countableBaseSpaceCoarse
  refine ⟨@IsConnected.mk CountableBaseSpace countableBaseSpaceCoarse fun x y ↦ ?_,
    Set.range cbEnt, ⟨?_, fun E hE ↦ ?_⟩, ?_⟩
  · exact isControlled_countableBaseSpaceCoarse_iff.mpr ⟨max x.1 y.1, by
      rintro ⟨a, b⟩ hab
      rcases mem_singleton_iff.mp hab with ⟨rfl, rfl⟩
      exact Or.inl ⟨le_max_left _ _, le_max_right _ _⟩⟩
  · rintro _ ⟨n, rfl⟩; exact isControlled_countableBaseSpaceCoarse_iff.mpr ⟨n, Subset.rfl⟩
  · rcases isControlled_countableBaseSpaceCoarse_iff.mp hE with ⟨n, hn⟩
    exact ⟨cbEnt n, ⟨n, rfl⟩, hn⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨isControlled_countableBaseSpaceCoarse_iff.mpr ⟨n, Subset.rfl⟩, cbEnt_equivalence n⟩

/-- `countableBaseSpaceCoarse` is an ordinal coarse space. -/
theorem isOrdinalCoarse_countableBaseSpaceCoarse :
    @IsOrdinalCoarse CountableBaseSpace countableBaseSpaceCoarse := by
  let _ : CoarseSpace CountableBaseSpace := countableBaseSpaceCoarse
  refine (@isOrdinalCoarse_iff_exists_linear_isBase CountableBaseSpace _).mpr
    ⟨Set.range cbEnt, ⟨?_, fun E hE ↦ ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact isControlled_countableBaseSpaceCoarse_iff.mpr ⟨n, Subset.rfl⟩
  · rcases isControlled_countableBaseSpaceCoarse_iff.mp hE with ⟨n, hn⟩
    exact ⟨cbEnt n, ⟨n, rfl⟩, hn⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rcases le_total m n with hmn | hnm
    · exact Or.inl (cbEnt_mono hmn)
    · exact Or.inr (cbEnt_mono hnm)

/-- `CountableBaseSpace` has cardinality $\aleph_1$. -/
theorem mk_countableBaseSpace_eq_aleph_one : #CountableBaseSpace = ℵ₁ := by
  rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.mk_toType, Cardinal.card_ord,
    Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.mul_eq_right aleph0_lt_aleph_one.le (Cardinal.aleph0_le_aleph 1)
    (Cardinal.aleph0_ne_zero)

/-- Section 3 target-cofinality counterexample (lines 493–494): `(CountableBaseSpace,
countableBaseSpaceCoarse)` is a cellular ordinal space of cardinality $\aleph_1$ that admits no
coarse embedding into `Macrocube (#CountableBaseSpace) (#CountableBaseSpace)`. -/
theorem not_exists_isCoarseEmbedding_macrocube_self_cardinal :
    ¬ ∃ f : CountableBaseSpace → Macrocube (#CountableBaseSpace) (#CountableBaseSpace),
      @IsCoarseEmbedding CountableBaseSpace
        (Macrocube (#CountableBaseSpace) (#CountableBaseSpace))
        countableBaseSpaceCoarse
        (macrocubeCoarse (#CountableBaseSpace) (#CountableBaseSpace)) f := by
  classical
  let _ : CoarseSpace CountableBaseSpace := countableBaseSpaceCoarse
  let _ : CoarseSpace (Macrocube (#CountableBaseSpace) (#CountableBaseSpace)) :=
    macrocubeCoarse (#CountableBaseSpace) (#CountableBaseSpace)
  rintro ⟨f, hf⟩
  let κ := #CountableBaseSpace
  have hκ_eq : κ = ℵ₁ := mk_countableBaseSpace_eq_aleph_one
  have hκ_ord_pos : (0 : Ordinal.{0}) < κ.ord := by
    rw [hκ_eq, Cardinal.ord_pos]
    exact aleph0_pos.trans aleph0_lt_aleph_one
  let α₀ : κ.ord.ToType := ordZero κ.ord hκ_ord_pos
  have hm_ex : ∀ n : ℕ, ∃ m : κ.ord.ToType,
      Prod.map f f '' cbEnt n ⊆ macrocubeEntourage κ κ m := fun n ↦ by
    have hctrl : IsControlled (cbEnt n) :=
      isControlled_countableBaseSpaceCoarse_iff.mpr ⟨n, Subset.rfl⟩
    exact (isControlled_macrocubeCoarse_iff_of_nonempty ⟨α₀⟩).mp (hf.isBornologous hctrl)
  let α : ℕ → κ.ord.ToType := fun n ↦ Classical.choose (hm_ex n)
  have hα_spec : ∀ n : ℕ, Prod.map f f '' cbEnt n ⊆ macrocubeEntourage κ κ (α n) :=
    fun n ↦ Classical.choose_spec (hm_ex n)
  have hord_eq : κ.ord = ω₁ := by rw [hκ_eq, Cardinal.ord_aleph 1]
  have hlt_ord : (⨆ n : ℕ, (Ordinal.ToType.mk.symm (α n) : Ordinal.{0})) < κ.ord := by
    have hω1_lt : (⨆ n : ℕ, (Ordinal.ToType.mk.symm (α n) : Ordinal.{0})) < ω₁ :=
      Ordinal.iSup_lt_omega_one fun n ↦ by
        rw [← hord_eq]
        exact (Ordinal.ToType.mk.symm (α n)).2
    rwa [← hord_eq] at hω1_lt
  let αstar : κ.ord.ToType :=
    Ordinal.ToType.mk ⟨⨆ n : ℕ, (Ordinal.ToType.mk.symm (α n) : Ordinal.{0}), hlt_ord⟩
  have hα_le : ∀ n : ℕ, α n ≤ αstar := fun n ↦ by
    rw [← Ordinal.ToType.mk.symm.le_iff_le]
    change (Ordinal.ToType.mk.symm (α n) : Ordinal.{0}) ≤
      (Ordinal.ToType.mk.symm αstar : Ordinal.{0})
    rw [OrderIso.symm_apply_apply]
    exact Ordinal.le_iSup (fun m ↦ (Ordinal.ToType.mk.symm (α m) : Ordinal.{0})) n
  have hK_pre : IsControlled (Prod.map f f ⁻¹' macrocubeEntourage κ κ αstar) :=
    hf.preimage_isControlled
      ((isControlled_macrocubeCoarse_iff_of_nonempty ⟨α₀⟩).mpr ⟨αstar, Subset.rfl⟩)
  rcases isControlled_countableBaseSpaceCoarse_iff.mp hK_pre with ⟨N, hN⟩
  let x₀ : CountableBaseSpace := (0, ordZero (ℵ₁ : Cardinal.{0}).ord
    (by rw [Cardinal.ord_pos]; exact aleph0_pos.trans aleph0_lt_aleph_one))
  let x₁ : CountableBaseSpace := (N + 1, x₀.2)
  have hfx : (f x₀, f x₁) ∈ macrocubeEntourage κ κ αstar :=
    macrocubeEntourage_mono (hα_le (N + 1))
      (hα_spec (N + 1) ⟨(x₀, x₁), Or.inl ⟨Nat.zero_le (N + 1), le_rfl⟩, rfl⟩)
  have hcb : (x₀, x₁) ∈ cbEnt N := @hN (x₀, x₁) hfx
  rcases hcb with ⟨_, hx₁N⟩ | heq
  · exact Nat.not_succ_le_self N hx₁N
  · exact Nat.succ_ne_zero N (congrArg Prod.fst heq).symm

/-- `(CountableBaseSpace, countableBaseSpaceCoarse)` admits a global selector by Theorem 3. -/
theorem admitsGlobalSelector_countableBaseSpaceCoarse :
    @AdmitsGlobalSelector CountableBaseSpace countableBaseSpaceCoarse :=
  @thm3_admitsGlobalSelector_of_cellular_ordinal CountableBaseSpace countableBaseSpaceCoarse
    isCellularCoarse_countableBaseSpaceCoarse isOrdinalCoarse_countableBaseSpaceCoarse

end CountableBaseNote

section Witnesses

private lemma aleph0_ord_pos : (0 : Ordinal.{0}) < (ℵ₀ : Cardinal.{0}).ord := by
  rw [Cardinal.ord_pos]
  exact aleph0_pos

/-- Non-discrete witness: `(Macrocube 2 ℵ₀, macrocubeCoarse 2 ℵ₀)` is a cellular ordinal
space admitting a global selector, yet is not a discrete coarse space. -/
theorem not_isDiscreteCoarse_macrocubeCoarse_two_aleph0 :
    ¬ @IsDiscreteCoarse (Macrocube.{0} 2 ℵ₀) (macrocubeCoarse 2 ℵ₀) := by
  classical
  let _ : CoarseSpace (Macrocube.{0} 2 ℵ₀) := macrocubeCoarse 2 ℵ₀
  intro hdisc
  let i₀ : (ℵ₀ : Cardinal.{0}).ord.ToType := ordZero (ℵ₀ : Cardinal.{0}).ord aleph0_ord_pos
  let v₁ : (2 : Cardinal.{0}).ord.ToType := ordOne (2 : Cardinal.{0}).ord one_lt_two_ord
  let E := macrocubeEntourage.{0} 2 ℵ₀ i₀
  have hE : IsControlled E :=
    (isControlled_macrocubeCoarse_iff_of_nonempty ⟨i₀⟩).mpr ⟨i₀, Subset.rfl⟩
  rcases hdisc.exists_isBounded_image_subset hE with ⟨B, ⟨F, hF_fin, R, hR, hBR⟩, himg⟩
  rcases (isControlled_macrocubeCoarse_iff_of_nonempty ⟨i₀⟩).mp hR with ⟨α, hRα⟩
  have hα_fin : {γ : (ℵ₀ : Cardinal.{0}).ord.ToType | γ ≤ α}.Finite := by
    let o : Ordinal.{0} := (Ordinal.ToType.mk.symm α : Ordinal.{0})
    have ho : o < ω := by
      simpa [o, Cardinal.ord_aleph0] using (Ordinal.ToType.mk.symm α).2
    rcases Ordinal.lt_omega0.mp ho with ⟨n, hn⟩
    have hsub : {γ : (ℵ₀ : Cardinal.{0}).ord.ToType | γ ≤ α} ⊆
        (fun k : Fin (n + 1) ↦ Ordinal.ToType.mk ⟨k.1, by
          rw [Cardinal.ord_aleph0]; exact Ordinal.natCast_lt_omega0 k.1⟩) '' Set.univ := by
      intro γ hγα
      have hγ_lt : (Ordinal.ToType.mk.symm γ : Ordinal.{0}) ≤ n := by
        rw [← hn]
        exact Ordinal.ToType.mk.symm.le_iff_le.mpr hγα
      rcases Ordinal.lt_omega0.mp (hγ_lt.trans_lt (Ordinal.natCast_lt_omega0 n)) with ⟨m, hm⟩
      have hm_le : m ≤ n := by
        rw [hm] at hγ_lt
        exact Nat.cast_le.mp hγ_lt
      refine ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, mem_univ _, ?_⟩
      apply Ordinal.ToType.mk.symm.injective
      apply Subtype.ext
      simpa using hm.symm
    exact (Set.finite_univ.image _).subset hsub
  let supp : Set (ℵ₀ : Cardinal.{0}).ord.ToType :=
    ⋃ s ∈ F, {i : (ℵ₀ : Cardinal.{0}).ord.ToType |
      ∃ h : 0 < (2 : Cardinal.{0}).ord, s.toFun i ≠ ordZero (2 : Cardinal.{0}).ord h}
  have hsupp_fin : ({γ : (ℵ₀ : Cardinal.{0}).ord.ToType | γ ≤ α} ∪ supp).Finite :=
    hα_fin.union (hF_fin.biUnion fun s _ ↦ s.finite_support)
  have hinf : (Set.univ : Set (ℵ₀ : Cardinal.{0}).ord.ToType).Infinite := by
    rw [Set.infinite_univ_iff, ← Cardinal.aleph0_le_mk_iff, Cardinal.mk_toType, Cardinal.card_ord]
  obtain ⟨β, _, hβ_not⟩ := (hinf.sdiff hsupp_fin).nonempty
  have hα_lt_β : α < β := lt_of_not_ge fun hβα ↦ hβ_not (Or.inl hβα)
  let x : Macrocube.{0} 2 ℵ₀ := Macrocube.single zero_lt_two_ord β v₁
  let y : Macrocube.{0} 2 ℵ₀ :=
    { toFun := fun j ↦ if j = i₀ then v₁ else x.toFun j
      finite_support := ((finite_singleton i₀).union x.finite_support).subset fun j ⟨h, hj⟩ ↦ by
        change (if j = i₀ then v₁ else x.toFun j) ≠ ordZero (2 : Cardinal.{0}).ord h at hj
        split_ifs at hj with hji
        · exact Or.inl (mem_singleton_iff.mpr hji)
        · exact Or.inr ⟨h, hj⟩ }
  have hi₀_lt_β : i₀ < β := (ordZero_le aleph0_ord_pos α).trans_lt hα_lt_β
  have hx_not_B : x ∉ B := fun hxB ↦ by
    rcases hBR hxB with ⟨s, hsF, hsx⟩
    have heq : s.toFun β = x.toFun β := hRα hsx β hα_lt_β
    have hs0 : s.toFun β = ordZero (2 : Cardinal.{0}).ord zero_lt_two_ord := by
      by_contra hne
      exact hβ_not (Or.inr (mem_biUnion hsF ⟨zero_lt_two_ord, hne⟩))
    rw [hs0, Macrocube.toFun_single_self] at heq
    exact (ordZero_lt_ordOne zero_lt_two_ord one_lt_two_ord).ne heq
  have hy_mem : y ∈ E.image {x} := ⟨x, mem_singleton x, fun γ hγ ↦ by
    have hγ_ne : γ ≠ i₀ := hγ.ne'
    change x.toFun γ = if γ = i₀ then v₁ else x.toFun γ
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hγ_ne).symm⟩
  have hy_eq : y = x := mem_singleton_iff.mp (himg x hx_not_B hy_mem)
  have heq : y.toFun i₀ = x.toFun i₀ := congrArg (fun z ↦ z.toFun i₀) hy_eq
  have hxi₀ : x.toFun i₀ = ordZero (2 : Cardinal.{0}).ord zero_lt_two_ord :=
    Macrocube.toFun_single_ne zero_lt_two_ord hi₀_lt_β.ne v₁
  have hyi₀ : y.toFun i₀ = v₁ := by
    change (if i₀ = i₀ then v₁ else x.toFun i₀) = v₁
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  rw [hyi₀, hxi₀] at heq
  exact (ordZero_lt_ordOne zero_lt_two_ord one_lt_two_ord).ne.symm heq

end Witnesses

end Papers.arxiv_2102_02053

