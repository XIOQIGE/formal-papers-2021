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

public import Papers.arxiv_2101_02042.Preliminaries
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Infinite Dihedral Group Actions, Fragmentations, and Line-Like Orbits

Formalization of the infinite dihedral group and Nekrashevych fragmentation machinery supporting
Corollary 1.3 (`Nekrashevych`) of Szőke, *"Topological full groups of line-like minimal group
actions are amenable"* (`arXiv:2101.02042v1`), under standard Lean axioms:

- **Cayley graph of $D_\infty$**: symmetric generating set `dihedralGenSet = {sr 0, sr 1}` for
  `DihedralGroup 0`, bijection `dihedralCayleyToInt : DihedralGroup 0 → ℤ`, exact distance
  identity on the left Schreier graph, `IntQuasiIsometry ... 1 0 0`, and
  `Metric.IsQuasiIsometric`.
- **Topological freeness and free orbits**: any continuous minimal action of `DihedralGroup 0` on
  a Cantor space `X` is topologically free (`isTopologicallyFree_dihedralGroup_of_isCantorSpace`)
  and admits a point with trivial stabilizer (`exists_trivial_stabilizer_dihedralGroup`) by the
  Baire category theorem.
- **Fragmentations**: `IsFragmentation` of a homeomorphism, finite generation (`Group.FG`,
  `closure_preimage_union_eq_top`), orbit equality with `DihedralGroup 0`, minimality, and
  $(1, 0, 0)$-quasi-isometry to $\mathbb{Z}$ on the free-orbit left Schreier graph
  (`intQuasiIsometry_leftSchreier_closure_union`, `isQuasiIsometric_leftSchreier_closure_union`,
  `exists_orbit_isQuasiIsometric_closure_union`).
-/

public section

noncomputable section

open Set Function Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2101_02042

/-! ### 1. Cayley Graph of `DihedralGroup 0` and Quasi-Isometry to `ℤ` -/

section DihedralCayley

/-- Standard Coxeter generating set `{sr 0, sr 1}` of `DihedralGroup 0`. -/
def dihedralGenSet : Finset (DihedralGroup 0) := {DihedralGroup.sr 0, DihedralGroup.sr 1}

/-- Definitional unfolding of `dihedralGenSet`. -/
theorem dihedralGenSet_def : dihedralGenSet = {DihedralGroup.sr 0, DihedralGroup.sr 1} := by rfl

/-- Membership characterization for `dihedralGenSet`. -/
@[simp, grind =]
theorem mem_dihedralGenSet_iff {g : DihedralGroup 0} :
    g ∈ dihedralGenSet ↔ g = DihedralGroup.sr 0 ∨ g = DihedralGroup.sr 1 := by
  simp [dihedralGenSet]

/-- The generating set `dihedralGenSet` is symmetric as a subset of `DihedralGroup 0`. -/
theorem dihedralGenSet_symm :
    (dihedralGenSet : Set (DihedralGroup 0))⁻¹ = (dihedralGenSet : Set (DihedralGroup 0)) := by
  ext g
  simp only [Set.mem_inv, Finset.mem_coe, mem_dihedralGenSet_iff]
  exact ⟨fun h ↦ by rcases h with h | h <;> [left; right] <;> simpa using congrArg Inv.inv h,
    fun h ↦ by rcases h with rfl | rfl <;> simp⟩

/-- The generating set `{sr 0, sr 1}` generates `DihedralGroup 0`. -/
theorem closure_dihedralGenSet_eq_top :
    Subgroup.closure (dihedralGenSet : Set (DihedralGroup 0)) = ⊤ := by
  rw [eq_top_iff]; intro g _
  have h0 : DihedralGroup.sr 0 ∈ Subgroup.closure (dihedralGenSet : Set (DihedralGroup 0)) :=
    Subgroup.subset_closure (by simp)
  have h1 : DihedralGroup.sr 1 ∈ Subgroup.closure (dihedralGenSet : Set (DihedralGroup 0)) :=
    Subgroup.subset_closure (by simp)
  have hr1 : DihedralGroup.r 1 ∈ Subgroup.closure (dihedralGenSet : Set (DihedralGroup 0)) := by
    simpa [DihedralGroup.sr_mul_sr] using Subgroup.mul_mem _ h0 h1
  have hr : ∀ k : ZMod 0,
      DihedralGroup.r k ∈ Subgroup.closure (dihedralGenSet : Set (DihedralGroup 0)) := fun k ↦ by
    have hk : (DihedralGroup.r 1 : DihedralGroup 0) ^ (ZMod.cast k : ℤ) = DihedralGroup.r k := by
      rw [DihedralGroup.r_one_zpow]; rfl
    simpa [hk] using Subgroup.zpow_mem _ hr1 (ZMod.cast k : ℤ)
  rcases g with k | k
  · exact hr k
  · simpa [DihedralGroup.sr_mul_r] using Subgroup.mul_mem _ h0 (hr k)

/-- Explicit bijection `DihedralGroup 0 → ℤ` identifying the Cayley graph of `DihedralGroup 0`
with the integer line. -/
def dihedralCayleyToInt : DihedralGroup 0 → ℤ
  | DihedralGroup.r k => 2 * (ZMod.cast k : ℤ)
  | DihedralGroup.sr k => 2 * (ZMod.cast k : ℤ) - 1

/-- Definitional unfolding of `dihedralCayleyToInt`. -/
theorem dihedralCayleyToInt_def :
    dihedralCayleyToInt = fun d ↦ match d with
      | DihedralGroup.r k => 2 * (ZMod.cast k : ℤ)
      | DihedralGroup.sr k => 2 * (ZMod.cast k : ℤ) - 1 := by rfl

/-- Evaluation of `dihedralCayleyToInt` on a rotation `r k`. -/
@[simp, grind =]
theorem dihedralCayleyToInt_r (k : ZMod 0) :
    dihedralCayleyToInt (DihedralGroup.r k) = 2 * (ZMod.cast k : ℤ) := by rfl

/-- Evaluation of `dihedralCayleyToInt` on a reflection `sr k`. -/
@[simp, grind =]
theorem dihedralCayleyToInt_sr (k : ZMod 0) :
    dihedralCayleyToInt (DihedralGroup.sr k) = 2 * (ZMod.cast k : ℤ) - 1 := by rfl

/-- `dihedralCayleyToInt` is a bijection between `DihedralGroup 0` and `ℤ`. -/
theorem dihedralCayleyToInt_bijective : Function.Bijective dihedralCayleyToInt := by
  let toZ0 : ℤ → ZMod 0 := Int.cast
  let inv : ℤ → DihedralGroup 0 := fun n ↦
    if n % 2 = 0 then DihedralGroup.r (toZ0 (n / 2)) else DihedralGroup.sr (toZ0 ((n + 1) / 2))
  have hcast : ∀ a : ℤ, (ZMod.cast (toZ0 a) : ℤ) = a := fun a ↦ by
    dsimp only [toZ0]; rw [ZMod.cast_intCast (dvd_refl 0), Int.cast_id]
  have hback : ∀ k : ZMod 0, toZ0 (ZMod.cast k : ℤ) = k := fun _ ↦ rfl
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun d ↦ ?_, fun n ↦ ?_⟩
  · rcases d with k | k <;> dsimp only [inv, dihedralCayleyToInt] <;> split_ifs with hn
    · rw [show (2 * (ZMod.cast k : ℤ)) / 2 = (ZMod.cast k : ℤ) by omega, hback]
    · omega
    · omega
    · rw [show ((2 * (ZMod.cast k : ℤ) - 1) + 1) / 2 = (ZMod.cast k : ℤ) by omega, hback]
  · dsimp only [inv]; split_ifs with hn
    · rw [dihedralCayleyToInt_r, hcast]; omega
    · rw [dihedralCayleyToInt_sr, hcast]; omega

private lemma dihedralCayleyToInt_sr_step_pair (d : DihedralGroup 0) :
    (dihedralCayleyToInt (DihedralGroup.sr 0 * d) = dihedralCayleyToInt d - 1 ∧
      dihedralCayleyToInt (DihedralGroup.sr 1 * d) = dihedralCayleyToInt d + 1) ∨
    (dihedralCayleyToInt (DihedralGroup.sr 0 * d) = dihedralCayleyToInt d + 1 ∧
      dihedralCayleyToInt (DihedralGroup.sr 1 * d) = dihedralCayleyToInt d - 1) := by
  have hadd (a b : ZMod 0) : (ZMod.cast (a + b) : ℤ) = ZMod.cast a + ZMod.cast b := rfl
  have hsub (a b : ZMod 0) : (ZMod.cast (a - b) : ℤ) = ZMod.cast a - ZMod.cast b := rfl
  have hone : (ZMod.cast (1 : ZMod 0) : ℤ) = 1 := rfl
  rcases d with k | k
  · left; simp only [DihedralGroup.sr_mul_r, zero_add, dihedralCayleyToInt_sr,
      dihedralCayleyToInt_r, hadd, hone, true_and]; omega
  · right; simp only [DihedralGroup.sr_mul_sr, sub_zero, dihedralCayleyToInt_r,
      dihedralCayleyToInt_sr, hsub, hone]; omega

/-- Left multiplication by `{sr 0, sr 1}` moves `dihedralCayleyToInt d` by `± 1`. -/
theorem dihedralCayleyToInt_sr_step (d : DihedralGroup 0) :
    ({dihedralCayleyToInt (DihedralGroup.sr 0 * d),
        dihedralCayleyToInt (DihedralGroup.sr 1 * d)} : Set ℤ) =
      {dihedralCayleyToInt d + 1, dihedralCayleyToInt d - 1} := by
  rcases dihedralCayleyToInt_sr_step_pair d with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    [rw [h0, h1, Set.pair_comm]; rw [h0, h1]]

/-- Exact distance formula in the Cayley graph of `DihedralGroup 0` with respect to
`dihedralGenSet`. -/
theorem dist_leftSchreier_dihedralGenSet (d₁ d₂ : DihedralGroup 0) :
    (SimpleGraph.leftSchreier (DihedralGroup 0) (X := DihedralGroup 0)
        (dihedralGenSet : Set (DihedralGroup 0))).dist d₁ d₂ =
      (dihedralCayleyToInt d₁ - dihedralCayleyToInt d₂).natAbs := by
  let Γ := SimpleGraph.leftSchreier (DihedralGroup 0) (X := DihedralGroup 0)
    (dihedralGenSet : Set (DihedralGroup 0))
  have hconn : Γ.Connected := SimpleGraph.connected_leftSchreier _ closure_dihedralGenSet_eq_top
  have hstep : ∀ {a s : DihedralGroup 0}, s ∈ dihedralGenSet →
      (dihedralCayleyToInt a - dihedralCayleyToInt (s * a)).natAbs = 1 := fun hs ↦ by
    rcases mem_dihedralGenSet_iff.mp hs with rfl | rfl <;>
      rcases dihedralCayleyToInt_sr_step_pair _ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      first | (rw [h0]; omega) | (rw [h1]; omega)
  have hle : ∀ {u v : DihedralGroup 0} (w : Γ.Walk u v),
      (dihedralCayleyToInt u - dihedralCayleyToInt v).natAbs ≤ w.length := by
    intro u v w; induction w with
    | nil => simp
    | @cons a b c hadj w' ih =>
      rw [SimpleGraph.leftSchreier_adj_of_symm _ dihedralGenSet_symm] at hadj
      rcases hadj with ⟨_, s, hs, rfl⟩
      have htri := Int.natAbs_add_le (dihedralCayleyToInt a - dihedralCayleyToInt (s * a))
        (dihedralCayleyToInt (s * a) - dihedralCayleyToInt c)
      rw [sub_add_sub_cancel, hstep hs] at htri
      simpa only [SimpleGraph.Walk.length_cons, Nat.add_comm 1] using
        htri.trans (Nat.add_le_add_left ih 1)
  have hge : ∀ (n : ℕ) (u v : DihedralGroup 0),
      (dihedralCayleyToInt u - dihedralCayleyToInt v).natAbs = n → Γ.dist u v ≤ n := by
    intro n; induction n with
    | zero =>
      intro u v h0
      have heq : u = v := dihedralCayleyToInt_bijective.1 (by omega)
      simp [heq]
    | succ k ih =>
      intro u v hk
      have hex : ∃ s ∈ dihedralGenSet,
          (dihedralCayleyToInt (s * u) - dihedralCayleyToInt v).natAbs = k := by
        rcases dihedralCayleyToInt_sr_step_pair u with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
          by_cases hlt : dihedralCayleyToInt u < dihedralCayleyToInt v
        · exact ⟨DihedralGroup.sr 1, by simp, by omega⟩
        · exact ⟨DihedralGroup.sr 0, by simp, by omega⟩
        · exact ⟨DihedralGroup.sr 0, by simp, by omega⟩
        · exact ⟨DihedralGroup.sr 1, by simp, by omega⟩
      obtain ⟨s, hs, hsk⟩ := hex
      have hne : u ≠ s * u := fun heq ↦ by
        have h1 := hstep (a := u) hs
        rw [← heq, sub_self, Int.natAbs_zero] at h1; exact one_ne_zero h1.symm
      have hadj : Γ.Adj u (s * u) := (SimpleGraph.leftSchreier_adj _).mpr ⟨hne, s, hs, Or.inl rfl⟩
      calc Γ.dist u v ≤ Γ.dist u (s * u) + Γ.dist (s * u) v := hconn.dist_triangle
        _ ≤ 1 + k := Nat.add_le_add (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le (ih _ v hsk)
        _ = k + 1 := Nat.add_comm 1 k
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist d₁ d₂
  exact le_antisymm (hge _ d₁ d₂ rfl) ((hle w).trans_eq hw)

/-- `dihedralCayleyToInt` is a `(1, 0, 0)`-quasi-isometry from the Cayley graph of
`DihedralGroup 0` to `ℤ`. -/
theorem intQuasiIsometry_dihedralGroup :
    IntQuasiIsometry
      (SimpleGraph.leftSchreier (DihedralGroup 0) (X := DihedralGroup 0)
        (dihedralGenSet : Set (DihedralGroup 0)))
      1 0 0 dihedralCayleyToInt := by
  rw [intQuasiIsometry_iff]
  refine ⟨le_rfl, le_rfl, le_rfl, fun x y ↦ ?_, fun n ↦ ?_⟩
  · have hdist :
        ((SimpleGraph.leftSchreier (DihedralGroup 0) (X := DihedralGroup 0)
            (dihedralGenSet : Set (DihedralGroup 0))).dist x y : ℝ) =
          |(dihedralCayleyToInt x : ℝ) - dihedralCayleyToInt y| := by
      rw [dist_leftSchreier_dihedralGenSet, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    rw [inv_one, one_mul, sub_zero, add_zero, hdist]; exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨x, hx⟩ := dihedralCayleyToInt_bijective.2 n; exact ⟨x, by simp [hx]⟩

/-- The Cayley graph of `DihedralGroup 0` with respect to `{sr 0, sr 1}` is quasi-isometric
to `ℤ`. -/
theorem isQuasiIsometric_dihedralGroup :
    let : Fact (SimpleGraph.leftSchreier (DihedralGroup 0) (X := DihedralGroup 0)
        (dihedralGenSet : Set (DihedralGroup 0))).Connected :=
      ⟨SimpleGraph.connected_leftSchreier _ closure_dihedralGenSet_eq_top⟩
    Metric.IsQuasiIsometric
      (SimpleGraph.leftSchreier (DihedralGroup 0) (X := DihedralGroup 0)
        (dihedralGenSet : Set (DihedralGroup 0))).WithGraphDist ℤ := by
  let : Fact (SimpleGraph.leftSchreier (DihedralGroup 0) (X := DihedralGroup 0)
      (dihedralGenSet : Set (DihedralGroup 0))).Connected :=
    ⟨SimpleGraph.connected_leftSchreier _ closure_dihedralGenSet_eq_top⟩
  exact intQuasiIsometry_dihedralGroup.isQuasiIsometric

end DihedralCayley

/-! ### 2. Topological Freeness and Free Orbits of Minimal `DihedralGroup 0` Actions -/

section TopologicalFreeness

private lemma smul_mem_fixedBy_r {X : Type*} [MulAction (DihedralGroup 0) X]
    {m : ZMod 0} (h : DihedralGroup 0) {x : X}
    (hx : x ∈ MulAction.fixedBy X (DihedralGroup.r m)) :
    h • x ∈ MulAction.fixedBy X (DihedralGroup.r m) := by
  rw [MulAction.mem_fixedBy] at hx ⊢
  have hneg : DihedralGroup.r (-m) • x = x := by
    have := congrArg (DihedralGroup.r (-m) • ·) hx; simpa [← mul_smul] using this.symm
  rcases h with k | k
  · rw [← mul_smul, show DihedralGroup.r m * DihedralGroup.r k = DihedralGroup.r k *
      DihedralGroup.r m by simp [DihedralGroup.r_mul_r, add_comm], mul_smul, hx]
  · rw [← mul_smul, show DihedralGroup.r m * DihedralGroup.sr k = DihedralGroup.sr k *
      DihedralGroup.r (-m) by simp [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
      sub_eq_add_neg], mul_smul, hneg]

private lemma interior_fixedBy_r_eq_empty {X : Type*} [TopologicalSpace X] [T1Space X]
    [Infinite X] [MulAction (DihedralGroup 0) X] [MulAction.IsMinimal (DihedralGroup 0) X]
    {m : ZMod 0} (hm : m ≠ 0) :
    interior (MulAction.fixedBy X (DihedralGroup.r m)) = ∅ := by
  classical
  by_contra hne
  have hne' : (interior (MulAction.fixedBy X (DihedralGroup.r m))).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr hne
  have hall : ∀ x : X, DihedralGroup.r m • x = x := fun x ↦ by
    have hxU : x ∈ ⋃ h : DihedralGroup 0,
        h • interior (MulAction.fixedBy X (DihedralGroup.r m)) := by
      rw [IsOpen.iUnion_smul (DihedralGroup 0) isOpen_interior hne']; trivial
    obtain ⟨h, _, hy, rfl⟩ := Set.mem_iUnion.mp hxU
    exact smul_mem_fixedBy_r h (interior_subset hy)
  have hpow : ∀ (q : ℤ) (x : X), DihedralGroup.r (m * (Int.cast q : ZMod 0)) • x = x := by
    intro q x; rw [← DihedralGroup.r_zpow m q]
    have hnat : ∀ (n : ℕ) (z : X), (DihedralGroup.r m) ^ n • z = z := fun n z ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_smul, hall, ih]
    cases q with
    | ofNat n => exact hnat n x
    | negSucc n => rw [zpow_negSucc, inv_smul_eq_iff]; exact (hnat (n + 1) x).symm
  let mz : ℤ := ZMod.cast m; let M : ℕ := mz.natAbs
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let F : Set X :=
    ((Finset.range M).image (fun j : ℕ ↦ DihedralGroup.r (j : ZMod 0) • x₀) : Finset X) ∪
      ((Finset.range M).image (fun j : ℕ ↦ DihedralGroup.sr (j : ZMod 0) • x₀) : Finset X)
  have hF_fin : F.Finite := (Finset.finite_toSet _).union (Finset.finite_toSet _)
  have horb_sub : MulAction.orbit (DihedralGroup 0) x₀ ⊆ F := by
    rintro _ ⟨g, rfl⟩
    have hrem : ∀ k : ZMod 0,
        ∃ j : ℕ, j < M ∧ ∃ q : ℤ, k = (j : ZMod 0) + m * (Int.cast q : ZMod 0) := fun k ↦ by
      let kz : ℤ := ZMod.cast k; have hm_z : mz ≠ 0 := hm
      have h0 : 0 ≤ kz % mz := Int.emod_nonneg kz hm_z
      have hlt : kz % mz < (M : ℤ) := (Int.emod_lt_abs kz hm_z).trans_eq (Int.abs_eq_natAbs mz)
      refine ⟨(kz % mz).toNat, Int.ofNat_lt.mp (by rwa [Int.toNat_of_nonneg h0]), kz / mz, ?_⟩
      change kz = ↑(kz % mz).toNat + mz * (kz / mz)
      rw [Int.toNat_of_nonneg h0, Int.emod_add_mul_ediv]
    rcases g with k | k <;> obtain ⟨j, hj, q, hkq⟩ := hrem k
    · rw [hkq, ← DihedralGroup.r_mul_r]; dsimp only; rw [mul_smul, hpow q x₀]
      exact Set.mem_union_left _
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
    · rw [hkq, ← DihedralGroup.sr_mul_r]; dsimp only; rw [mul_smul, hpow q x₀]
      exact Set.mem_union_right _
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
  have huniv_sub : (Set.univ : Set X) ⊆ F := by
    rw [← (MulAction.dense_orbit (DihedralGroup 0) x₀).closure_eq]
    exact closure_minimal horb_sub hF_fin.isClosed
  have : Finite X := Set.finite_univ_iff.mp (hF_fin.subset huniv_sub)
  exact not_finite_iff_infinite.mpr inferInstance this

/-- Every continuous minimal action of `DihedralGroup 0` on an infinite compact Hausdorff space
`X` (in particular, any Cantor space) is topologically free. -/
theorem isTopologicallyFree_dihedralGroup_of_isCantorSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Infinite X] [MulAction (DihedralGroup 0) X]
    [ContinuousConstSMul (DihedralGroup 0) X] [MulAction.IsMinimal (DihedralGroup 0) X] :
    MulAction.IsTopologicallyFree (DihedralGroup 0) X := by
  rw [MulAction.isTopologicallyFree_iff]
  rintro (m | k) hg
  · exact interior_fixedBy_r_eq_empty fun h ↦ hg (by simp [h])
  · by_contra hne
    let U := interior (MulAction.fixedBy X (DihedralGroup.sr k))
    have hne' : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hsr : DihedralGroup.sr k • U = U := by
      ext y; simp only [Set.mem_smul_set]
      refine ⟨?_, fun hy ↦ ⟨y, hy, MulAction.mem_fixedBy.mp (interior_subset hy)⟩⟩
      rintro ⟨x, hx, rfl⟩; rwa [MulAction.mem_fixedBy.mp (interior_subset hx)]
    have hsmul_U : ∀ h : DihedralGroup 0, ∃ t : ZMod 0, h • U = DihedralGroup.r t • U := by
      rintro (t | m)
      · exact ⟨t, rfl⟩
      · exact ⟨k - m, by rw [show DihedralGroup.sr m = DihedralGroup.r (k - m) *
          DihedralGroup.sr k by simp [DihedralGroup.r_mul_sr], mul_smul, hsr]⟩
    obtain ⟨I, hI⟩ := (isCompact_univ (X := X)).exists_finite_cover_smul
      (G := DihedralGroup 0) isOpen_interior hne'
    choose τ hτ using hsmul_U; let T : Finset (ZMod 0) := I.image τ
    have hcov : (⋃ t ∈ T, DihedralGroup.r t • U) = Set.univ := by
      refine Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ ?_
      obtain ⟨h, hhI, hx⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x)); rw [hτ h] at hx
      exact Set.mem_iUnion₂.mpr ⟨τ h, Finset.mem_image_of_mem τ hhI, hx⟩
    have hZinf : Infinite (ZMod 0) := Int.infinite
    obtain ⟨s, hs⟩ := hZinf.exists_notMem_finset T; obtain ⟨x₀, hx₀⟩ := hne'
    obtain ⟨t, htT, y₀, hy₀, hyx⟩ := Set.mem_iUnion₂.mp
      (hcov.symm ▸ Set.mem_univ (DihedralGroup.r s • x₀))
    dsimp only at hyx
    have hts : t - s ≠ 0 := fun h ↦ hs (sub_eq_zero.mp h ▸ htT)
    have h2ts : (2 * (t - s) : ZMod 0) ≠ 0 := by
      change (2 : ℤ) * ((ZMod.cast t : ℤ) - ZMod.cast s) ≠ 0
      have hts' : (ZMod.cast t : ℤ) - ZMod.cast s ≠ 0 := hts; omega
    have hinter_ne : (U ∩ DihedralGroup.r (t - s) • U).Nonempty := by
      refine ⟨x₀, hx₀, y₀, hy₀, ?_⟩
      calc DihedralGroup.r (t - s) • y₀
            = DihedralGroup.r (-s) • (DihedralGroup.r t • y₀) := by
              rw [← mul_smul, DihedralGroup.r_mul_r, add_comm, ← sub_eq_add_neg]
        _ = (DihedralGroup.r s)⁻¹ • (DihedralGroup.r s • x₀) := by rw [hyx, DihedralGroup.inv_r]
        _ = x₀ := inv_smul_smul _ _
    have hinter_sub :
        U ∩ DihedralGroup.r (t - s) • U ⊆
          MulAction.fixedBy X (DihedralGroup.r (2 * (t - s))) := by
      intro z ⟨hzU, w, hwU, hwz⟩
      have hz_fix : DihedralGroup.sr k • z = z := MulAction.mem_fixedBy.mp (interior_subset hzU)
      have hw_fix : DihedralGroup.sr k • w = w := MulAction.mem_fixedBy.mp (interior_subset hwU)
      have hw_eq : DihedralGroup.r (-(t - s)) • z = w := by
        rw [← hwz, ← mul_smul, DihedralGroup.r_mul_r, neg_add_cancel,
          DihedralGroup.r_zero, one_smul]
      have hprod : DihedralGroup.r (2 * (t - s)) =
          DihedralGroup.r (t - s) * DihedralGroup.sr k *
            DihedralGroup.r (-(t - s)) * DihedralGroup.sr k := by
        simp [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]; ring
      rw [MulAction.mem_fixedBy, hprod, mul_smul, mul_smul, mul_smul, hz_fix, hw_eq, hw_fix,
        ← hw_eq, ← mul_smul, DihedralGroup.r_mul_r, add_neg_cancel,
        DihedralGroup.r_zero, one_smul]
    obtain ⟨z, hz⟩ := hinter_ne
    have hz_int : z ∈ interior (MulAction.fixedBy X (DihedralGroup.r (2 * (t - s)))) :=
      mem_interior.mpr ⟨_, hinter_sub, isOpen_interior.inter (isOpen_interior.smul _), hz⟩
    rw [interior_fixedBy_r_eq_empty h2ts] at hz_int; exact Set.notMem_empty z hz_int

/-- Any continuous minimal action of `DihedralGroup 0` on an infinite compact Hausdorff space `X`
(in particular, any Cantor space) admits a point with trivial stabilizer. -/
theorem exists_trivial_stabilizer_dihedralGroup {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Infinite X] [MulAction (DihedralGroup 0) X]
    [ContinuousConstSMul (DihedralGroup 0) X] [MulAction.IsMinimal (DihedralGroup 0) X] :
    ∃ x₀ : X, ∀ g : DihedralGroup 0, g • x₀ = x₀ → g = 1 := by
  have : MulAction.IsTopologicallyFree (DihedralGroup 0) X :=
    isTopologicallyFree_dihedralGroup_of_isCantorSpace
  have : Countable (ZMod 0) := (inferInstance : Countable ℤ)
  have : Countable (DihedralGroup 0) := DihedralGroup.equivSum.countable_iff.mpr inferInstance
  have hdense : Dense (⋂ g ∈ ({g : DihedralGroup 0 | g ≠ 1} : Set (DihedralGroup 0)),
      (MulAction.fixedBy X g)ᶜ) :=
    dense_biInter_of_isOpen
      (fun g _ ↦ (isClosed_eq (continuous_const_smul g) continuous_id).isOpen_compl)
      (Set.to_countable _)
      (fun _ hg ↦ interior_eq_empty_iff_dense_compl.mp (MulAction.interior_fixedBy_eq_empty hg))
  obtain ⟨x₀, hx₀⟩ := hdense.nonempty
  exact ⟨x₀, fun g hgx ↦ by_contra fun hne ↦
    Set.mem_iInter₂.mp hx₀ g hne (MulAction.mem_fixedBy.mpr hgx)⟩

end TopologicalFreeness

/-! ### 3. Fragmentations and Orbit / Schreier Graph Reduction -/

section Fragmentation

/-- A finite subgroup `A ≤ (X ≃ₜ X)` is a *fragmentation* of a homeomorphism `a : X ≃ₜ X` if
every `h ∈ A` acts at each `x ∈ X` as either `x` or `a x`, and every `x ∈ X` is moved to `a x` by
some `h ∈ A`. -/
def IsFragmentation {X : Type*} [TopologicalSpace X] (a : X ≃ₜ X) (A : Subgroup (X ≃ₜ X)) :
    Prop :=
  Finite A ∧ (∀ h ∈ A, ∀ x : X, h x = x ∨ h x = a x) ∧ ∀ x : X, ∃ h ∈ A, h x = a x

/-- Definitional unfolding of `IsFragmentation`. -/
theorem isFragmentation_def {X : Type*} [TopologicalSpace X] (a : X ≃ₜ X)
    (A : Subgroup (X ≃ₜ X)) :
    IsFragmentation a A =
      (Finite A ∧ (∀ h ∈ A, ∀ x : X, h x = x ∨ h x = a x) ∧ ∀ x : X, ∃ h ∈ A, h x = a x) := by
  rfl

/-- Logical characterization of `IsFragmentation`. -/
@[simp, grind =]
theorem isFragmentation_iff {X : Type*} [TopologicalSpace X] (a : X ≃ₜ X)
    (A : Subgroup (X ≃ₜ X)) :
    IsFragmentation a A ↔
      Finite A ∧ (∀ h ∈ A, ∀ x : X, h x = x ∨ h x = a x) ∧ ∀ x : X, ∃ h ∈ A, h x = a x := by
  rfl

/-- The generating set `Subtype.val ⁻¹' (A ∪ B)` inside `G = ⟨A ∪ B⟩` is finite whenever `A` and
`B` are fragmentations. -/
theorem finite_preimage_union_of_isFragmentation {X : Type*} [TopologicalSpace X] {a b : X ≃ₜ X}
    {A B : Subgroup (X ≃ₜ X)} (hA : IsFragmentation a A) (hB : IsFragmentation b B) :
    (Subtype.val ⁻¹' ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))) :
      Set (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))))).Finite :=
  ((Set.finite_coe_iff.mp hA.1).union (Set.finite_coe_iff.mp hB.1)).preimage
    Subtype.val_injective.injOn

/-- The generating set `Subtype.val ⁻¹' (A ∪ B)` inside `G = ⟨A ∪ B⟩` is symmetric. -/
theorem inv_preimage_union_subgroup {X : Type*} [TopologicalSpace X] (A B : Subgroup (X ≃ₜ X)) :
    (Subtype.val ⁻¹' ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))) :
      Set (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))))⁻¹ =
      Subtype.val ⁻¹' ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))) := by
  ext ⟨g, hg⟩
  simp only [Set.mem_inv, Set.mem_preimage, Subgroup.coe_inv, Set.mem_union, SetLike.mem_coe,
    Subgroup.inv_mem_iff]

/-- The subgroup `G = ⟨A ∪ B⟩` is generated by `Subtype.val ⁻¹' (A ∪ B)`. -/
theorem closure_preimage_union_eq_top {X : Type*} [TopologicalSpace X] (A B : Subgroup (X ≃ₜ X)) :
    Subgroup.closure
        (Subtype.val ⁻¹' ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))) :
          Set (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))))) = ⊤ :=
  SimpleGraph.closure_preimage_val_eq_top _

/-- If `A` and `B` are fragmentations, then `G = ⟨A ∪ B⟩` is finitely generated. -/
theorem fg_closure_union_of_isFragmentation {X : Type*} [TopologicalSpace X] {a b : X ≃ₜ X}
    {A B : Subgroup (X ≃ₜ X)} (hA : IsFragmentation a A) (hB : IsFragmentation b B) :
    Group.FG (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))) :=
  Group.fg_iff.mpr
    ⟨_, closure_preimage_union_eq_top A B, finite_preimage_union_of_isFragmentation hA hB⟩

section FragmentationGroup

variable {X : Type*} [TopologicalSpace X] [MulAction (DihedralGroup 0) X]
  [ContinuousConstSMul (DihedralGroup 0) X] {A B : Subgroup (X ≃ₜ X)}

/-- `G = ⟨A ∪ B⟩` and `DihedralGroup 0` have identical orbits on `X`. -/
theorem orbit_closure_union_eq_dihedralGroup
    (hA : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 0 : DihedralGroup 0)) A)
    (hB : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 1 : DihedralGroup 0)) B) (x : X) :
    MulAction.orbit (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))) x =
      MulAction.orbit (DihedralGroup 0) x := by
  let G := Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))
  have hG_to_D : ∀ h : X ≃ₜ X, h ∈ G → ∀ z : X, ∃ d : DihedralGroup 0, h z = d • z := by
    intro h hh
    refine Subgroup.closure_induction
      (p := fun k _ ↦ ∀ z : X, ∃ d : DihedralGroup 0, k z = d • z)
      (fun k hk z ↦ ?_) (fun z ↦ ⟨1, by simp⟩) (fun k₁ k₂ _ _ ih₁ ih₂ z ↦ ?_)
      (fun k _ ih z ↦ ?_) hh
    · rcases hk with hkA | hkB
      · rcases hA.2.1 k hkA z with hk | hk <;>
          [exact ⟨1, by simpa using hk⟩; exact ⟨DihedralGroup.sr 0, hk⟩]
      · rcases hB.2.1 k hkB z with hk | hk <;>
          [exact ⟨1, by simpa using hk⟩; exact ⟨DihedralGroup.sr 1, hk⟩]
    · obtain ⟨d₂, hd₂⟩ := ih₂ z; obtain ⟨d₁, hd₁⟩ := ih₁ (k₂ z)
      exact ⟨d₁ * d₂, by rw [Homeomorph.mul_apply, hd₁, hd₂, mul_smul]⟩
    · obtain ⟨d, hd⟩ := ih (k⁻¹ z)
      refine ⟨d⁻¹, (inv_smul_eq_iff.mpr ?_).symm⟩
      rw [← hd]; exact (Homeomorph.apply_symm_apply k z).symm
  have hD_to_G : ∀ d : DihedralGroup 0, ∀ z : X, ∃ g : G, g • z = d • z := fun d ↦ by
    have hd : d ∈ Subgroup.closure (dihedralGenSet : Set (DihedralGroup 0)) := by
      rw [closure_dihedralGenSet_eq_top]; trivial
    refine Subgroup.closure_induction
      (p := fun k _ ↦ ∀ z : X, ∃ g : G, g • z = k • z)
      (fun s hs z ↦ ?_) (fun z ↦ ⟨1, by simp⟩) (fun k₁ k₂ _ _ ih₁ ih₂ z ↦ ?_)
      (fun k _ ih z ↦ ?_) hd
    · rw [Finset.mem_coe, mem_dihedralGenSet_iff] at hs
      rcases hs with rfl | rfl
      · obtain ⟨h, hhA, hhz⟩ := hA.2.2 z; exact ⟨⟨h, Subgroup.subset_closure (Or.inl hhA)⟩, hhz⟩
      · obtain ⟨h, hhB, hhz⟩ := hB.2.2 z; exact ⟨⟨h, Subgroup.subset_closure (Or.inr hhB)⟩, hhz⟩
    · obtain ⟨g₂, hg₂⟩ := ih₂ z; obtain ⟨g₁, hg₁⟩ := ih₁ (k₂ • z)
      exact ⟨g₁ * g₂, by rw [mul_smul, hg₂, hg₁, ← mul_smul]⟩
    · obtain ⟨g, hg⟩ := ih (k⁻¹ • z)
      exact ⟨g⁻¹, inv_smul_eq_iff.mpr (by rw [hg, smul_inv_smul])⟩
  ext y; simp only [MulAction.mem_orbit_iff]
  refine ⟨?_, fun ⟨d, hd⟩ ↦ hd ▸ hD_to_G d x⟩
  rintro ⟨g, rfl⟩; obtain ⟨d, hd⟩ := hG_to_D g.1 g.2 x; exact ⟨d, hd.symm⟩

/-- If `DihedralGroup 0` acts minimally on `X`, then so does `G = ⟨A ∪ B⟩` for any
fragmentations `A, B` of `sr 0` and `sr 1`. -/
theorem isMinimal_closure_union_of_isFragmentation [MulAction.IsMinimal (DihedralGroup 0) X]
    (hA : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 0 : DihedralGroup 0)) A)
    (hB : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 1 : DihedralGroup 0)) B) :
    MulAction.IsMinimal (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))) X :=
  ⟨fun x ↦ by
    rw [orbit_closure_union_eq_dihedralGroup hA hB x]
    exact MulAction.dense_orbit (DihedralGroup 0) x⟩

/-- At any free-orbit point `x₀ : X`, the left Schreier graph of `G = ⟨A ∪ B⟩` on `G • x₀` with
respect to `Subtype.val ⁻¹' (A ∪ B)` admits a `(1, 0, 0)`-quasi-isometry to `ℤ`. -/
theorem intQuasiIsometry_leftSchreier_closure_union
    (hA : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 0 : DihedralGroup 0)) A)
    (hB : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 1 : DihedralGroup 0)) B)
    {x₀ : X} (hx₀ : ∀ d : DihedralGroup 0, d • x₀ = x₀ → d = 1) :
    ∃ f : MulAction.orbit (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))) x₀ → ℤ,
      IntQuasiIsometry (SimpleGraph.leftSchreier
          (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))))
          (X := MulAction.orbit
            (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))) x₀)
          (Subtype.val ⁻¹' ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))))
        1 0 0 f := by
  let G := Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))
  let SG : Set G := Subtype.val ⁻¹' ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))
  let ΓD := SimpleGraph.leftSchreier (DihedralGroup 0) (X := DihedralGroup 0)
    (dihedralGenSet : Set (DihedralGroup 0))
  let ΓG := SimpleGraph.leftSchreier G (X := MulAction.orbit G x₀) SG
  have horb : ∀ d : DihedralGroup 0, d • x₀ ∈ MulAction.orbit G x₀ := fun d ↦ by
    rw [orbit_closure_union_eq_dihedralGroup hA hB x₀]; exact MulAction.mem_orbit x₀ d
  have hinj : Function.Injective (fun d : DihedralGroup 0 ↦
      (⟨d • x₀, horb d⟩ : MulAction.orbit G x₀)) := fun d₁ d₂ h12 ↦ by
    have hv : d₁ • x₀ = d₂ • x₀ := congrArg Subtype.val h12
    exact eq_of_inv_mul_eq_one (hx₀ (d₁⁻¹ * d₂) (by rw [mul_smul, ← hv, inv_smul_smul]))
  have hsurj : Function.Surjective (fun d : DihedralGroup 0 ↦
      (⟨d • x₀, horb d⟩ : MulAction.orbit G x₀)) := by
    rintro ⟨y, hy⟩; rw [orbit_closure_union_eq_dihedralGroup hA hB x₀] at hy
    obtain ⟨d, rfl⟩ := MulAction.mem_orbit_iff.mp hy; exact ⟨d, rfl⟩
  let eEquiv : DihedralGroup 0 ≃ MulAction.orbit G x₀ := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  let eIso : ΓD ≃g ΓG :=
    { toEquiv := eEquiv
      map_rel_iff' := by
        intro d₁ d₂
        rw [SimpleGraph.leftSchreier_adj_of_symm G (inv_preimage_union_subgroup A B),
          SimpleGraph.leftSchreier_adj_of_symm (DihedralGroup 0) dihedralGenSet_symm]
        constructor
        · rintro ⟨hne, g, hgSG, hg_eq⟩
          refine ⟨eEquiv.injective.ne_iff.mp hne, ?_⟩
          have hval : d₂ • x₀ = g.1 (d₁ • x₀) := congrArg Subtype.val hg_eq
          have hne_val : d₁ • x₀ ≠ d₂ • x₀ := fun h ↦ hne (Subtype.ext h)
          rcases hgSG with hgA | hgB
          · rcases hA.2.1 g.1 hgA (d₁ • x₀) with hfix | hmv
            · exact False.elim (hne_val (hfix ▸ hval).symm)
            · refine ⟨DihedralGroup.sr 0, by simp, hinj (Subtype.ext ?_)⟩
              dsimp only; rw [hval, hmv]; exact (mul_smul (DihedralGroup.sr 0) d₁ x₀).symm
          · rcases hB.2.1 g.1 hgB (d₁ • x₀) with hfix | hmv
            · exact False.elim (hne_val (hfix ▸ hval).symm)
            · refine ⟨DihedralGroup.sr 1, by simp, hinj (Subtype.ext ?_)⟩
              dsimp only; rw [hval, hmv]; exact (mul_smul (DihedralGroup.sr 1) d₁ x₀).symm
        · rintro ⟨hne, s, hs, rfl⟩
          refine ⟨eEquiv.injective.ne_iff.mpr hne, ?_⟩
          rw [Finset.mem_coe, mem_dihedralGenSet_iff] at hs
          rcases hs with rfl | rfl
          · obtain ⟨h, hhA, hh_eq⟩ := hA.2.2 (d₁ • x₀)
            refine ⟨⟨h, Subgroup.subset_closure (Or.inl hhA)⟩, Or.inl hhA, Subtype.ext ?_⟩
            change (DihedralGroup.sr 0 * d₁) • x₀ = h (d₁ • x₀); rw [mul_smul, hh_eq]; rfl
          · obtain ⟨h, hhB, hh_eq⟩ := hB.2.2 (d₁ • x₀)
            refine ⟨⟨h, Subgroup.subset_closure (Or.inr hhB)⟩, Or.inr hhB, Subtype.ext ?_⟩
            change (DihedralGroup.sr 1 * d₁) • x₀ = h (d₁ • x₀); rw [mul_smul, hh_eq]; rfl }
  refine ⟨dihedralCayleyToInt ∘ eIso.symm, ?_⟩
  have hqi := intQuasiIsometry_dihedralGroup; rw [intQuasiIsometry_iff]
  refine ⟨hqi.one_le, hqi.nonneg_beta, hqi.nonneg_gamma, fun x y ↦ ?_, fun n ↦ ?_⟩
  · have hdist : ΓG.dist x y = ΓD.dist (eIso.symm x) (eIso.symm y) := by simp [eIso.symm.dist_eq]
    rw [hdist]
    exact ⟨hqi.le_abs_sub (eIso.symm x) (eIso.symm y), hqi.abs_sub_le (eIso.symm x) (eIso.symm y)⟩
  · obtain ⟨d, hd⟩ := hqi.quasiDense n; exact ⟨eIso d, by simpa using hd⟩

/-- At any free-orbit point `x₀ : X`, the left Schreier graph of `G = ⟨A ∪ B⟩` on `G • x₀` with
respect to `Subtype.val ⁻¹' (A ∪ B)` is quasi-isometric to `ℤ`. -/
theorem isQuasiIsometric_leftSchreier_closure_union
    (hA : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 0 : DihedralGroup 0)) A)
    (hB : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 1 : DihedralGroup 0)) B)
    {x₀ : X} (hx₀ : ∀ d : DihedralGroup 0, d • x₀ = x₀ → d = 1) :
    let : Fact (SimpleGraph.leftSchreier
        (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))))
        (X := MulAction.orbit (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))) x₀)
        (Subtype.val ⁻¹' ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))))).Connected :=
      ⟨schreierOrbitConnected (closure_preimage_union_eq_top A B) x₀⟩
    Metric.IsQuasiIsometric (SimpleGraph.leftSchreier
        (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))))
        (X := MulAction.orbit (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))) x₀)
        (Subtype.val ⁻¹' ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))))).WithGraphDist ℤ := by
  let : Fact (SimpleGraph.leftSchreier
      (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))))
      (X := MulAction.orbit (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))) x₀)
      (Subtype.val ⁻¹' ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))))).Connected :=
    ⟨schreierOrbitConnected (closure_preimage_union_eq_top A B) x₀⟩
  obtain ⟨_, hf⟩ := intQuasiIsometry_leftSchreier_closure_union hA hB hx₀
  exact hf.isQuasiIsometric

/-- Combined orbit-QI existence for fragmentations of a minimal continuous `DihedralGroup 0`
action on an infinite compact Hausdorff space `X` (in particular, any Cantor space). -/
theorem exists_orbit_isQuasiIsometric_closure_union [CompactSpace X] [T2Space X] [Infinite X]
    [MulAction.IsMinimal (DihedralGroup 0) X]
    (hA : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 0 : DihedralGroup 0)) A)
    (hB : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 1 : DihedralGroup 0)) B) :
    ∃ x₀ : X,
      let : Fact (SimpleGraph.leftSchreier
          (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))))
          (X := MulAction.orbit (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))) x₀)
          (Subtype.val ⁻¹' ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))))).Connected :=
        ⟨schreierOrbitConnected (closure_preimage_union_eq_top A B) x₀⟩
      Metric.IsQuasiIsometric (SimpleGraph.leftSchreier
          (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))))
          (X := MulAction.orbit (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))) x₀)
          (Subtype.val ⁻¹' ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X))))).WithGraphDist ℤ :=
  let ⟨x₀, hx₀⟩ := exists_trivial_stabilizer_dihedralGroup (X := X)
  ⟨x₀, isQuasiIsometric_leftSchreier_closure_union hA hB hx₀⟩

end FragmentationGroup

end Fragmentation

end Papers.arxiv_2101_02042

end

end
