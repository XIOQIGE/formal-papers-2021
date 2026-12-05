module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Donoso, Lei Jin, Alejandro Maass,
   Yixiao Qiao, "Directional mean dimension and continuum-wise expansive ℤ^{𝕜}-actions",
   arXiv:2108.06308v2, https://arxiv.org/abs/2108.06308, DOI: https://doi.org/10.1090/proc/16027.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Amenable.SubspaceVolume
public import PaperLib.Topology.Dimension.WidthDimension
public import PaperLib.Topology.Hyperspace.OrderArc

/-!
# Continuous $\mathbb{Z}^k$-Actions, Continuum-Wise Expansiveness, and Dynamical Metrics

Foundational definitions and basic API for continuous $\mathbb{Z}^k$-actions on compact metric
spaces, coordinate-hyperplane subgroup restrictions $\mathbb{Z}_i^k$, anisotropic integer boxes,
expansiveness and continuum-wise expansiveness, dynamical metrics $d_\Omega^T$, and dynamical
$\varepsilon$-width dimensions $\mathrm{Widim}_\varepsilon(X, d_\Omega^T)$.

## Main declarations

- **Continuous $\mathbb{Z}^k$-actions and coordinate hyperplanes**:
  `Papers.arxiv_2108_06308.continuousVAdd_iff_continuousConstVAdd`,
  `Papers.arxiv_2108_06308.actionHomeomorph`,
  `Papers.arxiv_2108_06308.coordHyperplaneIncl`,
  `Papers.arxiv_2108_06308.coordHyperplaneProj`,
  `Papers.arxiv_2108_06308.restrictCoordHyperplane`,
  `Papers.arxiv_2108_06308.continuousConstVAdd_restrictCoordHyperplane`,
  `Papers.arxiv_2108_06308.intBox`,
  `Papers.arxiv_2108_06308.coordLineSeg`,
  `Papers.arxiv_2108_06308.intCube_nonempty`.
- **Expansiveness and continuum-wise expansiveness**:
  `Papers.arxiv_2108_06308.IsExpansiveWith`,
  `Papers.arxiv_2108_06308.IsExpansive`,
  `Papers.arxiv_2108_06308.IsContinuumWiseExpansiveWith`,
  `Papers.arxiv_2108_06308.IsContinuumWiseExpansive`,
  `Papers.arxiv_2108_06308.IsExpansiveWith.isContinuumWiseExpansiveWith`,
  `Papers.arxiv_2108_06308.IsExpansive.isContinuumWiseExpansive`.
- **Dynamical metrics and dynamical width dimension**:
  `Papers.arxiv_2108_06308.dynDist`,
  `Papers.arxiv_2108_06308.dynMetricSpace`,
  `Papers.arxiv_2108_06308.diam_dynMetricSpace_eq`,
  `Papers.arxiv_2108_06308.dynWidim`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.06308v2`, Sections 1–3,
lines 120, 146, 158–166, 185–186):

- Expansive actions and Subsection 2.2 (lines 120, 146):
  `continuousVAdd_iff_continuousConstVAdd`, `IsExpansiveWith`, `IsExpansive`,
  `IsContinuumWiseExpansiveWith`, `IsContinuumWiseExpansive`,
  `IsExpansiveWith.isContinuumWiseExpansiveWith`, `IsExpansive.isContinuumWiseExpansive`.
- Dynamical metrics and width dimension (Subsection 2.4, lines 158–166):
  `dynDist`, `dynMetricSpace`, `diam_dynMetricSpace_eq`, `dynWidim`.
- Coordinate hyperplane subgroup restriction $\mathbb{Z}_i^k$ (lines 185–186):
  `coordHyperplaneIncl`, `coordHyperplaneProj`, `restrictCoordHyperplane`.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2108_06308

section ActionHelpers

/-- Because `Fin k → ℤ` carries the discrete topology, joint continuity of the action map
`(n, x) ↦ n +ᵥ x` on `(Fin k → ℤ) × X` (`ContinuousVAdd`) is equivalent to continuity of each
individual translation `x ↦ n +ᵥ x` (`ContinuousConstVAdd`). -/
theorem continuousVAdd_iff_continuousConstVAdd (k : ℕ) (X : Type*) [TopologicalSpace X]
    [VAdd (Fin k → ℤ) X] :
    ContinuousVAdd (Fin k → ℤ) X ↔ ContinuousConstVAdd (Fin k → ℤ) X :=
  ⟨fun _ ↦ inferInstance, fun _ ↦
    ⟨continuous_prod_of_discrete_left.mpr fun n ↦ continuous_const_vadd n⟩⟩

/-- Homeomorphism of `X` given by the action of `n : Fin k → ℤ`. -/
def actionHomeomorph {k : ℕ} {X : Type*} [TopologicalSpace X] [AddAction (Fin k → ℤ) X]
    [ContinuousConstVAdd (Fin k → ℤ) X] (n : Fin k → ℤ) : X ≃ₜ X :=
  Homeomorph.vadd n

/-- Definitional formula for `actionHomeomorph`. -/
theorem actionHomeomorph_def {k : ℕ} {X : Type*} [TopologicalSpace X] [AddAction (Fin k → ℤ) X]
    [ContinuousConstVAdd (Fin k → ℤ) X] (n : Fin k → ℤ) :
    actionHomeomorph (X := X) n = Homeomorph.vadd n := rfl

@[simp, grind =]
theorem actionHomeomorph_apply {k : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X] (n : Fin k → ℤ) (x : X) :
    actionHomeomorph n x = n +ᵥ x := rfl

@[simp, grind =]
theorem actionHomeomorph_symm_apply {k : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X] (n : Fin k → ℤ) (x : X) :
    (actionHomeomorph n).symm x = (-n) +ᵥ x := rfl

@[simp]
theorem actionHomeomorph_zero {k : ℕ} (X : Type*) [TopologicalSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X] :
    actionHomeomorph (X := X) (0 : Fin k → ℤ) = Homeomorph.refl X := by
  ext x; simp

@[simp]
theorem actionHomeomorph_add {k : ℕ} {X : Type*} [TopologicalSpace X] [AddAction (Fin k → ℤ) X]
    [ContinuousConstVAdd (Fin k → ℤ) X] (m n : Fin k → ℤ) :
    actionHomeomorph (X := X) (m + n) = (actionHomeomorph n).trans (actionHomeomorph m) := by
  ext x; simp [add_vadd]

/-- The inverse homeomorphism of `actionHomeomorph n` is `actionHomeomorph (-n)`. -/
theorem actionHomeomorph_symm {k : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X] (n : Fin k → ℤ) :
    (actionHomeomorph (X := X) n).symm = actionHomeomorph (-n) := by
  ext x; simp

/-- Canonical additive subgroup embedding `(Fin (k - 1) → ℤ) →+ (Fin k → ℤ)` inserting `0` at
coordinate `i` onto the coordinate hyperplane `ℤ_i^k = ⟨e_i⟩^⊥ ∩ ℤ^k`. -/
def coordHyperplaneIncl {k : ℕ} (i : Fin k) : (Fin (k - 1) → ℤ) →+ (Fin k → ℤ) where
  toFun v j :=
    Fin.insertNth (α := fun _ ↦ ℤ) (i.cast (Nat.sub_add_cancel (Fin.pos i)).symm) 0 v
      (j.cast (Nat.sub_add_cancel (Fin.pos i)).symm)
  map_zero' := by
    ext j
    let hk : k - 1 + 1 = k := Nat.sub_add_cancel (Fin.pos i)
    let i' : Fin (k - 1 + 1) := i.cast hk.symm
    change Fin.insertNth (α := fun _ ↦ ℤ) i' 0 (0 : Fin (k - 1) → ℤ) (j.cast hk.symm) = 0
    rcases Fin.eq_self_or_eq_succAbove i' (j.cast hk.symm) with h | ⟨a, h⟩
    · rw [h, Fin.insertNth_apply_same]
    · rw [h, Fin.insertNth_apply_succAbove]; rfl
  map_add' v w := by
    ext j
    let hk : k - 1 + 1 = k := Nat.sub_add_cancel (Fin.pos i)
    let i' : Fin (k - 1 + 1) := i.cast hk.symm
    change Fin.insertNth (α := fun _ ↦ ℤ) i' 0 (v + w) (j.cast hk.symm) =
      Fin.insertNth (α := fun _ ↦ ℤ) i' 0 v (j.cast hk.symm) +
        Fin.insertNth (α := fun _ ↦ ℤ) i' 0 w (j.cast hk.symm)
    rcases Fin.eq_self_or_eq_succAbove i' (j.cast hk.symm) with h | ⟨a, h⟩
    · simp [h]
    · simp [h]

/-- Definitional formula for `coordHyperplaneIncl`. -/
theorem coordHyperplaneIncl_def {k : ℕ} (i : Fin k) (v : Fin (k - 1) → ℤ) (j : Fin k) :
    coordHyperplaneIncl i v j =
      Fin.insertNth (α := fun _ ↦ ℤ) (i.cast (Nat.sub_add_cancel (Fin.pos i)).symm) 0 v
        (j.cast (Nat.sub_add_cancel (Fin.pos i)).symm) := rfl

@[simp, grind =]
theorem coordHyperplaneIncl_apply_self {k : ℕ} (i : Fin k) (v : Fin (k - 1) → ℤ) :
    coordHyperplaneIncl i v i = 0 := by
  rw [coordHyperplaneIncl_def, Fin.insertNth_apply_same]

@[simp, grind =]
theorem coordHyperplaneIncl_apply_succAbove {k : ℕ} (i : Fin k) (v : Fin (k - 1) → ℤ)
    (a : Fin (k - 1)) :
    coordHyperplaneIncl i v
      (((i.cast (Nat.sub_add_cancel (Fin.pos i)).symm).succAbove a).cast
        (Nat.sub_add_cancel (Fin.pos i))) = v a := by
  rw [coordHyperplaneIncl_def]
  change Fin.insertNth (α := fun _ ↦ ℤ) (i.cast (Nat.sub_add_cancel (Fin.pos i)).symm) 0 v
    ((i.cast (Nat.sub_add_cancel (Fin.pos i)).symm).succAbove a) = v a
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℤ) _ 0 v a

/-- `coordHyperplaneIncl i` is injective. -/
theorem coordHyperplaneIncl_injective {k : ℕ} (i : Fin k) :
    Function.Injective (coordHyperplaneIncl i) := fun _ _ hvw ↦ by
  ext a
  have ha := congrArg
    (fun u : Fin k → ℤ ↦
      u (((i.cast (Nat.sub_add_cancel (Fin.pos i)).symm).succAbove a).cast
        (Nat.sub_add_cancel (Fin.pos i))))
    hvw
  simpa only [coordHyperplaneIncl_apply_succAbove] using ha

/-- Canonical projection `(Fin k → ℤ) →+ (Fin (k - 1) → ℤ)` deleting coordinate `i`. -/
def coordHyperplaneProj {k : ℕ} (i : Fin k) : (Fin k → ℤ) →+ (Fin (k - 1) → ℤ) where
  toFun u :=
    Fin.removeNth (i.cast (Nat.sub_add_cancel (Fin.pos i)).symm)
      (fun t ↦ u (t.cast (Nat.sub_add_cancel (Fin.pos i))))
  map_zero' := by ext a; rfl
  map_add' u w := by ext a; rfl

/-- Definitional formula for `coordHyperplaneProj`. -/
theorem coordHyperplaneProj_def {k : ℕ} (i : Fin k) (u : Fin k → ℤ) (a : Fin (k - 1)) :
    coordHyperplaneProj i u a =
      u (((i.cast (Nat.sub_add_cancel (Fin.pos i)).symm).succAbove a).cast
        (Nat.sub_add_cancel (Fin.pos i))) := rfl

@[simp]
theorem coordHyperplaneProj_comp_incl {k : ℕ} (i : Fin k) (v : Fin (k - 1) → ℤ) :
    coordHyperplaneProj i (coordHyperplaneIncl i v) = v := by
  ext a; rw [coordHyperplaneProj_def, coordHyperplaneIncl_apply_succAbove]

/-- Every `u : Fin k → ℤ` splits as `coordHyperplaneIncl i (coordHyperplaneProj i u) +
u i • Pi.single i 1`. -/
theorem coordHyperplaneIncl_proj_add_single {k : ℕ} (i : Fin k) (u : Fin k → ℤ) :
    coordHyperplaneIncl i (coordHyperplaneProj i u) +
      u i • (Pi.single i (1 : ℤ) : Fin k → ℤ) = u := by
  ext j
  have hk : k - 1 + 1 = k := Nat.sub_add_cancel (Fin.pos i)
  let i' : Fin (k - 1 + 1) := i.cast hk.symm
  rcases Fin.eq_self_or_eq_succAbove i' (j.cast hk.symm) with h | ⟨a, h⟩
  · have hj : j = i := Fin.ext (by simpa [i'] using congrArg (Fin.val (n := k - 1 + 1)) h)
    subst hj; simp
  · have hj : j = (i'.succAbove a).cast hk :=
      Fin.ext (by simpa using congrArg (Fin.val (n := k - 1 + 1)) h)
    have hne : j ≠ i := fun hji ↦ Fin.succAbove_ne i' a
      (Fin.ext (by simpa [i'] using congrArg (Fin.val (n := k)) (hj.symm.trans hji)))
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    simp only [hne, ↓reduceIte, mul_zero, add_zero]
    rw [hj, coordHyperplaneIncl_apply_succAbove, coordHyperplaneProj_def]

/-- Characterization of the range of `coordHyperplaneIncl i`. -/
theorem mem_range_coordHyperplaneIncl_iff {k : ℕ} {i : Fin k} {u : Fin k → ℤ} :
    u ∈ Set.range (coordHyperplaneIncl i) ↔ u i = 0 :=
  ⟨fun ⟨v, hv⟩ ↦ hv ▸ coordHyperplaneIncl_apply_self i v,
    fun hu ↦ ⟨coordHyperplaneProj i u, by simpa [hu] using coordHyperplaneIncl_proj_add_single i u⟩⟩

/-- `coordHyperplaneIncl i` maps `intCube (k - 1) N` into `intCube k N` and reflects
membership. -/
theorem coordHyperplaneIncl_mem_intCube_iff {k N : ℕ} {i : Fin k} {v : Fin (k - 1) → ℤ} :
    coordHyperplaneIncl i v ∈ Dynamics.intCube k N ↔ v ∈ Dynamics.intCube (k - 1) N := by
  rw [Dynamics.mem_intCube_iff, Dynamics.mem_intCube_iff]
  refine ⟨fun h a ↦ ?_, fun h j ↦ ?_⟩
  · simpa only [coordHyperplaneIncl_apply_succAbove] using
      h (((i.cast (Nat.sub_add_cancel (Fin.pos i)).symm).succAbove a).cast
        (Nat.sub_add_cancel (Fin.pos i)))
  · have hk : k - 1 + 1 = k := Nat.sub_add_cancel (Fin.pos i)
    let i' : Fin (k - 1 + 1) := i.cast hk.symm
    rcases Fin.eq_self_or_eq_succAbove i' (j.cast hk.symm) with hji | ⟨a, hja⟩
    · have hj : j = i := Fin.ext (by simpa [i'] using congrArg (Fin.val (n := k - 1 + 1)) hji)
      subst hj; rw [coordHyperplaneIncl_apply_self]
      exact ⟨neg_nonpos.mpr (Int.natCast_nonneg N), Int.natCast_nonneg N⟩
    · have hj : j = (i'.succAbove a).cast hk :=
        Fin.ext (by simpa using congrArg (Fin.val (n := k - 1 + 1)) hja)
      rw [hj, coordHyperplaneIncl_apply_succAbove]; exact h a

/-- The restricted `ℤ^{k - 1}`-action obtained by pulling back the `ℤ^k`-action along
`coordHyperplaneIncl i`. -/
@[instance_reducible]
def restrictCoordHyperplane {k : ℕ} {X : Type*} [AddAction (Fin k → ℤ) X] (i : Fin k) :
    AddAction (Fin (k - 1) → ℤ) X :=
  AddAction.compHom X (coordHyperplaneIncl i)

/-- Definitional formula for `restrictCoordHyperplane`. -/
theorem restrictCoordHyperplane_def {k : ℕ} {X : Type*} [AddAction (Fin k → ℤ) X] (i : Fin k) :
    restrictCoordHyperplane (X := X) i = AddAction.compHom X (coordHyperplaneIncl i) := rfl

@[simp]
theorem restrictCoordHyperplane_vadd {k : ℕ} {X : Type*} [AddAction (Fin k → ℤ) X] (i : Fin k)
    (v : Fin (k - 1) → ℤ) (x : X) :
    @VAdd.vadd (Fin (k - 1) → ℤ) X (restrictCoordHyperplane i).toVAdd v x =
      coordHyperplaneIncl i v +ᵥ x := rfl

/-- The restricted coordinate-hyperplane action is continuous in the space variable whenever
the ambient `ℤ^k`-action is. -/
theorem continuousConstVAdd_restrictCoordHyperplane {k : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X] (i : Fin k) :
    @ContinuousConstVAdd (Fin (k - 1) → ℤ) X _ (restrictCoordHyperplane i).toVAdd :=
  @ContinuousConstVAdd.mk (Fin (k - 1) → ℤ) X _ (restrictCoordHyperplane i).toVAdd fun v ↦
    continuous_const_vadd (coordHyperplaneIncl i v)

/-- Zero belongs to `Dynamics.intCube k N` for all `k, N`. -/
theorem zero_mem_intCube (k N : ℕ) : (0 : Fin k → ℤ) ∈ Dynamics.intCube k N := by
  rw [Dynamics.mem_intCube_iff]
  exact fun _ ↦ ⟨neg_nonpos.mpr (Int.natCast_nonneg N), Int.natCast_nonneg N⟩

/-- The integer cube `Dynamics.intCube k N` is always nonempty. -/
theorem intCube_nonempty (k N : ℕ) : (Dynamics.intCube k N).Nonempty :=
  ⟨0, zero_mem_intCube k N⟩

/-- Symmetry of `Dynamics.intCube k N` under negation. -/
theorem neg_mem_intCube {k N : ℕ} {u : Fin k → ℤ} (hu : u ∈ Dynamics.intCube k N) :
    -u ∈ Dynamics.intCube k N := by
  rw [Dynamics.mem_intCube_iff] at hu ⊢
  exact fun i ↦ ⟨neg_le_neg (hu i).2, neg_le.mp (hu i).1⟩

/-- The anisotropic integer box `[-N, N]^{k - 1} × [-M, M]` in `ℤ^k` with half-width `M` in
coordinate `i` and `N` in all remaining coordinates. -/
def intBox (k : ℕ) (i : Fin k) (N M : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun j ↦
    if j = i then Finset.Icc (-(M : ℤ)) M else Finset.Icc (-(N : ℤ)) N

/-- Definitional formula for `intBox`. -/
theorem intBox_def (k : ℕ) (i : Fin k) (N M : ℕ) :
    intBox k i N M =
      Fintype.piFinset fun j ↦
        if j = i then Finset.Icc (-(M : ℤ)) M else Finset.Icc (-(N : ℤ)) N := rfl

@[simp, grind =]
theorem mem_intBox_iff {k : ℕ} {i : Fin k} {N M : ℕ} {u : Fin k → ℤ} :
    u ∈ intBox k i N M ↔
      (-(M : ℤ) ≤ u i ∧ u i ≤ M) ∧ ∀ j : Fin k, j ≠ i → -(N : ℤ) ≤ u j ∧ u j ≤ N := by
  rw [intBox_def, Fintype.mem_piFinset]
  refine ⟨fun h ↦ ⟨by simpa using h i, fun j hj ↦ by simpa [hj] using h j⟩,
    fun ⟨hi, hne⟩ j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj; simpa using hi
  · simpa [hj] using hne j hj

/-- Zero belongs to `intBox k i N M`. -/
theorem zero_mem_intBox {k : ℕ} (i : Fin k) (N M : ℕ) :
    (0 : Fin k → ℤ) ∈ intBox k i N M := by
  rw [mem_intBox_iff]
  exact ⟨⟨neg_nonpos.mpr (Int.natCast_nonneg M), Int.natCast_nonneg M⟩,
    fun _ _ ↦ ⟨neg_nonpos.mpr (Int.natCast_nonneg N), Int.natCast_nonneg N⟩⟩

/-- `intBox k i N M` is always nonempty. -/
theorem intBox_nonempty {k : ℕ} (i : Fin k) (N M : ℕ) : (intBox k i N M).Nonempty :=
  ⟨0, zero_mem_intBox i N M⟩

/-- `intBox k i N N` coincides with `Dynamics.intCube k N`. -/
@[simp]
theorem intBox_self_eq_intCube {k : ℕ} (i : Fin k) (N : ℕ) :
    intBox k i N N = Dynamics.intCube k N := by
  ext u
  rw [intBox_def, Fintype.mem_piFinset, Dynamics.mem_intCube_iff]
  refine forall_congr' fun j ↦ ?_
  by_cases hj : j = i <;> simp [hj]

/-- Cardinality of `intBox k i N M` is `(2 * N + 1) ^ (k - 1) * (2 * M + 1)`. -/
@[simp, grind =]
theorem card_intBox {k : ℕ} (i : Fin k) (N M : ℕ) :
    (intBox k i N M).card = (2 * N + 1) ^ (k - 1) * (2 * M + 1) := by
  rw [intBox_def, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, Int.card_Icc]
  have hprod :
      (∏ j ∈ Finset.univ.erase i,
          (if j = i then Finset.Icc (-(M : ℤ)) M else Finset.Icc (-(N : ℤ)) N).card) =
        (2 * N + 1) ^ (k - 1) := by
    have hcongr :
        (∏ j ∈ Finset.univ.erase i,
            (if j = i then Finset.Icc (-(M : ℤ)) M else Finset.Icc (-(N : ℤ)) N).card) =
          ∏ _j ∈ Finset.univ.erase i, (2 * N + 1) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [hji, ↓reduceIte, Int.card_Icc]
      omega
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  rw [hprod, mul_comm]; congr 1; omega

/-- Finite integer segment `[-M, M] • e_i ⊆ ℤ^k` along the `i`-th coordinate axis. -/
def coordLineSeg {k : ℕ} (i : Fin k) (M : ℕ) : Finset (Fin k → ℤ) :=
  (Finset.Icc (-(M : ℤ)) M).image fun m ↦ m • (Pi.single i (1 : ℤ) : Fin k → ℤ)

/-- Definitional formula for `coordLineSeg`. -/
theorem coordLineSeg_def {k : ℕ} (i : Fin k) (M : ℕ) :
    coordLineSeg i M =
      (Finset.Icc (-(M : ℤ)) M).image fun m ↦ m • (Pi.single i (1 : ℤ) : Fin k → ℤ) := rfl

@[simp, grind =]
theorem mem_coordLineSeg_iff {k : ℕ} {i : Fin k} {M : ℕ} {u : Fin k → ℤ} :
    u ∈ coordLineSeg i M ↔
      ∃ m : ℤ, (-(M : ℤ) ≤ m ∧ m ≤ M) ∧ m • (Pi.single i (1 : ℤ) : Fin k → ℤ) = u := by
  simp [coordLineSeg_def]

/-- `intBox k i N M` is the bijective sum-image of `intCube (k - 1) N` and `coordLineSeg i M`. -/
theorem intBox_eq_image_prod {k : ℕ} (i : Fin k) (N M : ℕ) :
    intBox k i N M =
      (Dynamics.intCube (k - 1) N ×ˢ Finset.Icc (-(M : ℤ)) M).image
        fun p ↦ coordHyperplaneIncl i p.1 + p.2 • (Pi.single i (1 : ℤ) : Fin k → ℤ) := by
  ext u
  simp only [mem_intBox_iff, Finset.mem_image, Finset.mem_product, Dynamics.mem_intCube_iff,
    Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨hi, hne⟩
    refine ⟨coordHyperplaneProj i u, u i, ⟨fun a ↦ ?_, hi⟩,
      coordHyperplaneIncl_proj_add_single i u⟩
    rw [coordHyperplaneProj_def]
    refine hne _ fun heq ↦ Fin.succAbove_ne
      (i.cast (Nat.sub_add_cancel (Fin.pos i)).symm) a (Fin.ext ?_)
    simpa using congrArg (Fin.val (n := k)) heq
  · rintro ⟨v, m, ⟨hv, hm⟩, rfl⟩
    refine ⟨by simp [hm], fun j hj ↦ ?_⟩
    have hadd : (coordHyperplaneIncl i v + m • (Pi.single i (1 : ℤ) : Fin k → ℤ)) j =
        coordHyperplaneIncl i v j := by
      simp [hj]
    rw [hadd]
    exact (Dynamics.mem_intCube_iff.mp
      (coordHyperplaneIncl_mem_intCube_iff.mpr (Dynamics.mem_intCube_iff.mpr hv))) j

end ActionHelpers

section Expansiveness

/-- A `ℤ^k`-action on a metric space `X` is expansive with constant `c > 0` if any two distinct
points `x ≠ y` satisfy `dist (n +ᵥ x) (n +ᵥ y) > c` for some `n : Fin k → ℤ`. -/
def IsExpansiveWith (k : ℕ) (c : ℝ) (X : Type*) [MetricSpace X]
    [AddAction (Fin k → ℤ) X] : Prop :=
  0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ n : Fin k → ℤ, c < dist (n +ᵥ x) (n +ᵥ y)

/-- Definitional formula for `IsExpansiveWith`. -/
theorem isExpansiveWith_def (k : ℕ) (c : ℝ) (X : Type*) [MetricSpace X]
    [AddAction (Fin k → ℤ) X] :
    IsExpansiveWith k c X =
      (0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ n : Fin k → ℤ, c < dist (n +ᵥ x) (n +ᵥ y)) := rfl

@[simp, grind =]
theorem isExpansiveWith_iff {k : ℕ} {c : ℝ} {X : Type*} [MetricSpace X]
    [AddAction (Fin k → ℤ) X] :
    IsExpansiveWith k c X ↔
      0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ n : Fin k → ℤ, c < dist (n +ᵥ x) (n +ᵥ y) := Iff.rfl

/-- A `ℤ^k`-action on a metric space `X` is expansive if it is expansive with some constant
`c > 0`. -/
def IsExpansive (k : ℕ) (X : Type*) [MetricSpace X] [AddAction (Fin k → ℤ) X] : Prop :=
  ∃ c : ℝ, IsExpansiveWith k c X

/-- Definitional formula for `IsExpansive`. -/
theorem isExpansive_def (k : ℕ) (X : Type*) [MetricSpace X] [AddAction (Fin k → ℤ) X] :
    IsExpansive k X = ∃ c : ℝ, IsExpansiveWith k c X := rfl

@[simp, grind =]
theorem isExpansive_iff {k : ℕ} {X : Type*} [MetricSpace X] [AddAction (Fin k → ℤ) X] :
    IsExpansive k X ↔ ∃ c : ℝ, IsExpansiveWith k c X := Iff.rfl

/-- A `ℤ^k`-action on a metric space `X` is continuum-wise expansive with constant `c > 0` if
every nondegenerate subcontinuum `A` satisfies `diam ((n +ᵥ ·) '' A) > c` for some
`n : Fin k → ℤ`. -/
def IsContinuumWiseExpansiveWith (k : ℕ) (c : ℝ) (X : Type*) [MetricSpace X]
    [AddAction (Fin k → ℤ) X] : Prop :=
  0 < c ∧ ∀ A : TopologicalSpace.Subcontinua X, (A : Set X).Nontrivial →
    ∃ n : Fin k → ℤ, c < Metric.diam ((n +ᵥ ·) '' (A : Set X))

/-- Definitional formula for `IsContinuumWiseExpansiveWith`. -/
theorem isContinuumWiseExpansiveWith_def (k : ℕ) (c : ℝ) (X : Type*) [MetricSpace X]
    [AddAction (Fin k → ℤ) X] :
    IsContinuumWiseExpansiveWith k c X =
      (0 < c ∧ ∀ A : TopologicalSpace.Subcontinua X, (A : Set X).Nontrivial →
        ∃ n : Fin k → ℤ, c < Metric.diam ((n +ᵥ ·) '' (A : Set X))) := rfl

@[simp, grind =]
theorem isContinuumWiseExpansiveWith_iff {k : ℕ} {c : ℝ} {X : Type*} [MetricSpace X]
    [AddAction (Fin k → ℤ) X] :
    IsContinuumWiseExpansiveWith k c X ↔
      0 < c ∧ ∀ A : TopologicalSpace.Subcontinua X, (A : Set X).Nontrivial →
        ∃ n : Fin k → ℤ, c < Metric.diam ((n +ᵥ ·) '' (A : Set X)) := Iff.rfl

/-- A `ℤ^k`-action on a metric space `X` is continuum-wise expansive if it is continuum-wise
expansive with some constant `c > 0`. -/
def IsContinuumWiseExpansive (k : ℕ) (X : Type*) [MetricSpace X]
    [AddAction (Fin k → ℤ) X] : Prop :=
  ∃ c : ℝ, IsContinuumWiseExpansiveWith k c X

/-- Definitional formula for `IsContinuumWiseExpansive`. -/
theorem isContinuumWiseExpansive_def (k : ℕ) (X : Type*) [MetricSpace X]
    [AddAction (Fin k → ℤ) X] :
    IsContinuumWiseExpansive k X = ∃ c : ℝ, IsContinuumWiseExpansiveWith k c X := rfl

@[simp, grind =]
theorem isContinuumWiseExpansive_iff {k : ℕ} {X : Type*} [MetricSpace X]
    [AddAction (Fin k → ℤ) X] :
    IsContinuumWiseExpansive k X ↔ ∃ c : ℝ, IsContinuumWiseExpansiveWith k c X := Iff.rfl

/-- Every continuous expansive `ℤ^k`-action with constant `c` is continuum-wise expansive with
constant `c`. -/
theorem IsExpansiveWith.isContinuumWiseExpansiveWith {k : ℕ} {c : ℝ} {X : Type*} [MetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (h : IsExpansiveWith k c X) : IsContinuumWiseExpansiveWith k c X := by
  refine ⟨h.1, fun A hA ↦ ?_⟩
  obtain ⟨x, hxA, y, hyA, hxy⟩ := hA
  obtain ⟨n, hn⟩ := h.2 hxy
  have hbdd : Bornology.IsBounded ((n +ᵥ ·) '' (A : Set X)) :=
    (A.isCompact.image (continuous_const_vadd n)).isBounded
  exact ⟨n, hn.trans_le (Metric.dist_le_diam_of_mem hbdd ⟨x, hxA, rfl⟩ ⟨y, hyA, rfl⟩)⟩

/-- Every continuous expansive `ℤ^k`-action is continuum-wise expansive. -/
theorem IsExpansive.isContinuumWiseExpansive {k : ℕ} {X : Type*} [MetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (h : IsExpansive k X) : IsContinuumWiseExpansive k X :=
  let ⟨c, hc⟩ := h
  ⟨c, hc.isContinuumWiseExpansiveWith⟩

end Expansiveness

section DynMetric

section PseudoMetric

variable {k : ℕ} {X : Type*} [PseudoMetricSpace X] [VAdd (Fin k → ℤ) X]

/-- The dynamical metric $d_\Omega^T(x, y) = \max_{n \in \Omega} d(n +ᵥ x, n +ᵥ y)$ for a
nonempty finite set $\Omega \subseteq \mathbb{Z}^k$, guarded by `0` when $\Omega = \emptyset$. -/
noncomputable def dynDist (Ω : Finset (Fin k → ℤ)) (x y : X) : ℝ :=
  if h : Ω.Nonempty then Ω.sup' h fun n ↦ dist (n +ᵥ x) (n +ᵥ y) else 0

/-- Definitional formula for `dynDist`. -/
theorem dynDist_def (Ω : Finset (Fin k → ℤ)) (x y : X) :
    dynDist Ω x y =
      if h : Ω.Nonempty then Ω.sup' h fun n ↦ dist (n +ᵥ x) (n +ᵥ y) else 0 := rfl

@[simp, grind =]
theorem dynDist_empty (x y : X) : dynDist (k := k) (∅ : Finset (Fin k → ℤ)) x y = 0 := by
  simp [dynDist_def]

/-- Explicit `Finset.sup'` evaluation of `dynDist` on nonempty finite sets. -/
theorem dynDist_nonempty {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) (x y : X) :
    dynDist Ω x y = Ω.sup' hΩ fun n ↦ dist (n +ᵥ x) (n +ᵥ y) := by
  simp [dynDist_def, hΩ]

/-- Nonnegativity of `dynDist`. -/
theorem dynDist_nonneg (Ω : Finset (Fin k → ℤ)) (x y : X) : 0 ≤ dynDist Ω x y := by
  by_cases hΩ : Ω.Nonempty
  · rw [dynDist_nonempty hΩ]
    obtain ⟨n, hn⟩ := hΩ
    exact dist_nonneg.trans (Finset.le_sup' (fun m ↦ dist (m +ᵥ x) (m +ᵥ y)) hn)
  · simp [dynDist_def, hΩ]

@[simp]
theorem dynDist_self (Ω : Finset (Fin k → ℤ)) (x : X) : dynDist Ω x x = 0 := by
  by_cases hΩ : Ω.Nonempty
  · rw [dynDist_nonempty hΩ]
    have ⟨n, hn⟩ := hΩ
    refine le_antisymm (Finset.sup'_le hΩ _ fun _ _ ↦ by simp) ?_
    calc
      0 = dist (n +ᵥ x) (n +ᵥ x) := (dist_self _).symm
      _ ≤ Ω.sup' hΩ fun m ↦ dist (m +ᵥ x) (m +ᵥ x) :=
        Finset.le_sup' (fun m ↦ dist (m +ᵥ x) (m +ᵥ x)) hn
  · simp [dynDist_def, hΩ]

/-- Symmetry of `dynDist`. -/
theorem dynDist_comm (Ω : Finset (Fin k → ℤ)) (x y : X) :
    dynDist Ω x y = dynDist Ω y x := by
  by_cases hΩ : Ω.Nonempty
  · simp only [dynDist_nonempty hΩ, dist_comm]
  · simp [dynDist_def, hΩ]

/-- Triangle inequality for `dynDist`. -/
theorem dynDist_triangle (Ω : Finset (Fin k → ℤ)) (x y z : X) :
    dynDist Ω x z ≤ dynDist Ω x y + dynDist Ω y z := by
  by_cases hΩ : Ω.Nonempty
  · simp only [dynDist_nonempty hΩ]
    refine Finset.sup'_le hΩ _ fun n hn ↦ ?_
    calc
      dist (n +ᵥ x) (n +ᵥ z) ≤ dist (n +ᵥ x) (n +ᵥ y) + dist (n +ᵥ y) (n +ᵥ z) :=
        dist_triangle _ _ _
      _ ≤ (Ω.sup' hΩ fun m ↦ dist (m +ᵥ x) (m +ᵥ y)) +
          (Ω.sup' hΩ fun m ↦ dist (m +ᵥ y) (m +ᵥ z)) :=
        add_le_add (Finset.le_sup' (fun m ↦ dist (m +ᵥ x) (m +ᵥ y)) hn)
          (Finset.le_sup' (fun m ↦ dist (m +ᵥ y) (m +ᵥ z)) hn)
  · simp [dynDist_def, hΩ]

/-- Upper bound characterization for `dynDist` on nonempty finite sets. -/
theorem dynDist_le_iff {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) {x y : X} {r : ℝ} :
    dynDist Ω x y ≤ r ↔ ∀ n ∈ Ω, dist (n +ᵥ x) (n +ᵥ y) ≤ r := by
  rw [dynDist_nonempty hΩ, Finset.sup'_le_iff]

/-- Strict upper bound characterization for `dynDist` on nonempty finite sets. -/
theorem dynDist_lt_iff {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) {x y : X} {r : ℝ} :
    dynDist Ω x y < r ↔ ∀ n ∈ Ω, dist (n +ᵥ x) (n +ᵥ y) < r := by
  rw [dynDist_nonempty hΩ, Finset.sup'_lt_iff]

/-- Lower bound characterization for `dynDist` on nonempty finite sets. -/
theorem le_dynDist_iff {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) {x y : X} {r : ℝ} :
    r ≤ dynDist Ω x y ↔ ∃ n ∈ Ω, r ≤ dist (n +ᵥ x) (n +ᵥ y) := by
  rw [dynDist_nonempty hΩ, Finset.le_sup'_iff]

/-- Strict lower bound characterization for `dynDist` on nonempty finite sets. -/
theorem lt_dynDist_iff {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) {x y : X} {r : ℝ} :
    r < dynDist Ω x y ↔ ∃ n ∈ Ω, r < dist (n +ᵥ x) (n +ᵥ y) := by
  rw [dynDist_nonempty hΩ, Finset.lt_sup'_iff]

/-- Monotonicity of `dynDist` with respect to finite subset inclusion. -/
theorem dynDist_mono_finset {Ω₁ Ω₂ : Finset (Fin k → ℤ)} (h : Ω₁ ⊆ Ω₂) (x y : X) :
    dynDist Ω₁ x y ≤ dynDist Ω₂ x y := by
  by_cases h₁ : Ω₁.Nonempty
  · have h₂ : Ω₂.Nonempty := h₁.mono h
    rw [dynDist_le_iff h₁]
    intro n hn
    exact (le_dynDist_iff h₂).mpr ⟨n, h hn, le_rfl⟩
  · rw [dynDist_def]
    simp only [h₁, ↓reduceDIte]
    exact dynDist_nonneg Ω₂ x y

end PseudoMetric

section Metric

variable {k : ℕ} {X : Type*} [MetricSpace X] [AddAction (Fin k → ℤ) X]

/-- Point separation of `dynDist` for nonempty finite sets $\Omega$. -/
theorem dynDist_eq_zero_iff {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) {x y : X} :
    dynDist Ω x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have ⟨n, hn⟩ := hΩ
  have hdist : dist (n +ᵥ x) (n +ᵥ y) = 0 :=
    le_antisymm ((dynDist_le_iff hΩ).mp h.le n hn) dist_nonneg
  exact vadd_left_cancel n (dist_eq_zero.mp hdist)

variable [ContinuousConstVAdd (Fin k → ℤ) X]

/-- Open-set equivalence between the ambient topology on `X` and open balls of `dynDist Ω`. -/
theorem isOpen_iff_dynDist {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y : X, dynDist Ω x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    have ⟨n₀, hn₀⟩ := hΩ
    have hcont : ContinuousAt (fun y : X ↦ (-n₀) +ᵥ y) (n₀ +ᵥ x) :=
      (continuous_const_vadd (-n₀)).continuousAt
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (hcont.preimage_mem_nhds (hs.mem_nhds (by simpa using hx)))
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    have hdist : dist (n₀ +ᵥ y) (n₀ +ᵥ x) < ε := by
      rw [dist_comm]; exact (dynDist_lt_iff hΩ).mp hy n₀ hn₀
    simpa using hball hdist
  · intro hs
    refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
    obtain ⟨ε, hε, hsub⟩ := hs x hx
    let W : Set X := ⋂ n ∈ Ω, {y : X | dist (n +ᵥ x) (n +ᵥ y) < ε}
    have hW_open : IsOpen W := isOpen_biInter_finset fun n _ ↦
      isOpen_lt (continuous_const.dist (continuous_const_vadd n)) continuous_const
    refine mem_of_superset (hW_open.mem_nhds (mem_iInter₂.mpr fun _ _ ↦ by simpa using hε))
      fun y hy ↦ hsub y ?_
    rw [dynDist_lt_iff hΩ]
    exact fun n hn ↦ mem_iInter₂.mp hy n hn

/-- Genuine `MetricSpace X` instance induced by $d_\Omega^T$ for nonempty $\Omega$, whose
underlying `TopologicalSpace X` is definitionally equal to that of the ambient metric space. -/
@[instance_reducible]
noncomputable def dynMetricSpace {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) : MetricSpace X :=
  let pm := PseudoMetricSpace.ofDistTopology (dynDist Ω)
    (dynDist_self Ω) (dynDist_comm Ω) (dynDist_triangle Ω) (isOpen_iff_dynDist hΩ)
  { pm with
    eq_of_dist_eq_zero := fun {_ _} h ↦ (dynDist_eq_zero_iff hΩ).mp h }

@[simp]
theorem dynMetricSpace_dist {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) (x y : X) :
    @dist X (dynMetricSpace hΩ).toDist x y = dynDist Ω x y := rfl

/-- The dynamical metric $d_\Omega^T$ induces the exact same `TopologicalSpace` as the original
metric on `X` definitionally. -/
theorem dynMetricSpace_toTopologicalSpace_eq {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) :
    (dynMetricSpace (X := X) hΩ).toUniformSpace.toTopologicalSpace =
      ‹MetricSpace X›.toUniformSpace.toTopologicalSpace := rfl

/-- The diameter of a subset `A` with respect to `dynMetricSpace hΩ` equals
`sup_{n ∈ Ω} diam ((n +ᵥ ·) '' A)` whenever each translate `(n +ᵥ ·) '' A` is bounded. -/
theorem diam_dynMetricSpace_eq {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) {A : Set X}
    (hA : ∀ n ∈ Ω, Bornology.IsBounded ((n +ᵥ ·) '' A)) :
    @Metric.diam X (dynMetricSpace hΩ).toPseudoMetricSpace A =
      Ω.sup' hΩ fun n : Fin k → ℤ ↦ Metric.diam ((n +ᵥ ·) '' A) := by
  let supDiam : ℝ := Ω.sup' hΩ fun n : Fin k → ℤ ↦ Metric.diam ((n +ᵥ ·) '' A)
  have hsup_nonneg : 0 ≤ supDiam := by
    have ⟨n, hn⟩ := hΩ
    exact (Metric.diam_nonneg (s := (n +ᵥ ·) '' A)).trans
      (Finset.le_sup' (fun m : Fin k → ℤ ↦ Metric.diam ((m +ᵥ ·) '' A)) hn)
  have hAbdd : @Bornology.IsBounded X
      (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace.toBornology A := by
    refine (@Metric.isBounded_iff X (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace A).mpr
      ⟨supDiam, fun x hx y hy ↦ ?_⟩
    rw [show @dist X (@PseudoMetricSpace.toDist X
        (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace) x y = dynDist Ω x y from
      dynMetricSpace_dist hΩ x y, dynDist_le_iff hΩ]
    intro n hn
    exact (Metric.dist_le_diam_of_mem (hA n hn) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩).trans
      (Finset.le_sup' (fun m : Fin k → ℤ ↦ Metric.diam ((m +ᵥ ·) '' A)) hn)
  refine le_antisymm ?_ (Finset.sup'_le hΩ _ fun n hn ↦ ?_)
  · refine @Metric.diam_le_of_forall_dist_le X A (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace
        supDiam hsup_nonneg fun x hx y hy ↦ ?_
    rw [show @dist X (@PseudoMetricSpace.toDist X
        (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace) x y = dynDist Ω x y from
      dynMetricSpace_dist hΩ x y, dynDist_le_iff hΩ]
    intro n hn
    exact (Metric.dist_le_diam_of_mem (hA n hn) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩).trans
      (Finset.le_sup' (fun m : Fin k → ℤ ↦ Metric.diam ((m +ᵥ ·) '' A)) hn)
  · refine Metric.diam_le_of_forall_dist_le
        (@Metric.diam_nonneg X A (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h1 : dist (n +ᵥ x) (n +ᵥ y) ≤ dynDist Ω x y :=
      (le_dynDist_iff hΩ).mpr ⟨n, hn, le_rfl⟩
    have h2 : @dist X (@PseudoMetricSpace.toDist X
          (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace) x y ≤
        @Metric.diam X (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace A :=
      @Metric.dist_le_diam_of_mem X A x y (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace
        hAbdd hx hy
    rw [dynMetricSpace_dist] at h2
    exact h1.trans h2

/-- Compact-space specialization of `diam_dynMetricSpace_eq`. -/
theorem diam_dynMetricSpace_eq_of_compactSpace [CompactSpace X] {Ω : Finset (Fin k → ℤ)}
    (hΩ : Ω.Nonempty) (A : Set X) :
    @Metric.diam X (dynMetricSpace hΩ).toPseudoMetricSpace A =
      Ω.sup' hΩ fun n : Fin k → ℤ ↦ Metric.diam ((n +ᵥ ·) '' A) :=
  diam_dynMetricSpace_eq hΩ fun _ _ ↦ isCompact_univ.isBounded.subset (subset_univ _)

/-- Dynamical $\varepsilon$-width dimension $\mathrm{Widim}_\varepsilon(X, d_\Omega^T)$. -/
noncomputable def dynWidim (Ω : Finset (Fin k → ℤ)) (hΩ : Ω.Nonempty) (ε : ℝ) : ℕ :=
  @PaperLib.Metric.widthDim X (dynMetricSpace hΩ).toPseudoMetricSpace ε

/-- Definitional formula for `dynWidim`. -/
theorem dynWidim_def (Ω : Finset (Fin k → ℤ)) (hΩ : Ω.Nonempty) (ε : ℝ) :
    dynWidim (X := X) Ω hΩ ε =
      @PaperLib.Metric.widthDim X (dynMetricSpace hΩ).toPseudoMetricSpace ε := rfl

@[simp, grind =]
theorem dynWidim_of_isEmpty [IsEmpty X] (Ω : Finset (Fin k → ℤ)) (hΩ : Ω.Nonempty) (ε : ℝ) :
    dynWidim (X := X) Ω hΩ ε = 0 :=
  @PaperLib.Metric.widthDim_of_isEmpty X (dynMetricSpace hΩ).toPseudoMetricSpace ‹_› ε

/-- `dynWidim Ω hΩ` is antitone on `(0, ∞)` when `X` is compact. -/
theorem dynWidim_antitone [CompactSpace X] (Ω : Finset (Fin k → ℤ)) (hΩ : Ω.Nonempty)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h : ε₁ ≤ ε₂) :
    dynWidim (X := X) Ω hΩ ε₂ ≤ dynWidim (X := X) Ω hΩ ε₁ :=
  @PaperLib.Metric.widthDim_antitone X (dynMetricSpace hΩ).toPseudoMetricSpace ‹_› ε₁ ε₂ hε₁ h

/-- Metric comparison for `dynWidim` from pointwise control of `dynDist`. -/
theorem dynWidim_le_of_dynDist_lt [CompactSpace X]
    {Ω₁ Ω₂ : Finset (Fin k → ℤ)} (h₁ : Ω₁.Nonempty) (h₂ : Ω₂.Nonempty)
    {ε δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ x x' : X, dynDist Ω₁ x x' < δ → dynDist Ω₂ x x' < ε) :
    dynWidim (X := X) Ω₂ h₂ ε ≤ dynWidim (X := X) Ω₁ h₁ δ :=
  @PaperLib.Metric.widthDim_le_of_continuous_dist_lt X X
    (dynMetricSpace h₂).toPseudoMetricSpace (dynMetricSpace h₁).toPseudoMetricSpace
    ‹_› ε δ hδ id continuous_id hdist

/-- Subset monotonicity of `dynWidim` with respect to finite subsets $\Omega_1 \subseteq \Omega_2$
when `X` is compact. -/
theorem dynWidim_mono_finset [CompactSpace X] {Ω₁ Ω₂ : Finset (Fin k → ℤ)}
    (h₁ : Ω₁.Nonempty) (h₂ : Ω₂.Nonempty) (hsub : Ω₁ ⊆ Ω₂) {ε : ℝ} (hε : 0 < ε) :
    dynWidim (X := X) Ω₁ h₁ ε ≤ dynWidim (X := X) Ω₂ h₂ ε :=
  dynWidim_le_of_dynDist_lt h₂ h₁ hε fun x x' hlt ↦
    (dynDist_mono_finset hsub x x').trans_lt hlt

/-- Finite covering dimension upper bound for `dynWidim`. -/
theorem dynWidim_le_of_hasCoveringDimLE [CompactSpace X] {Ω : Finset (Fin k → ℤ)}
    (hΩ : Ω.Nonempty) {l : ℕ} (hdim : HasCoveringDimLE X l) {ε : ℝ} (hε : 0 < ε) :
    dynWidim (X := X) Ω hΩ ε ≤ l :=
  @PaperLib.Metric.widthDim_le_of_hasCoveringDimLE X
    (dynMetricSpace hΩ).toPseudoMetricSpace ‹_› l hdim ε hε

end Metric

end DynMetric

end Papers.arxiv_2108_06308
