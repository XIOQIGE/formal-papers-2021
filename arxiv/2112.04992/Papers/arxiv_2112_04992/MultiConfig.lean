module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Papers.arxiv_2112_04992.MarkSpace

import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UrysohnsLemma

/-!
# Simple and Multiple Configuration Spaces

Formalization of locally finite simple configurations $\Gamma$, countable spatial test families
$\mathcal{V} \subset C_{\mathrm{cs}}^+(X)$ with compact exhaustion cutoffs, rational isolating
bumps, and uniform approximation of nonnegative compactly supported functions, and multiple
configurations $\breve{\Gamma}$ (`MultiConfig V`) equipped with their series metric $d$, vague
topology, completeness, separability, Polish / Borel structure, and $G_\delta$ characterization of
simple configurations.

## Main declarations

- **Simple configurations**: `Papers.arxiv_2112_04992.SimpleConfig`,
  `Papers.arxiv_2112_04992.isClosed_of_locallyFinite`,
  `Papers.arxiv_2112_04992.SimpleConfig.isClosed_pts`.
- **Spatial test families**: `Papers.arxiv_2112_04992.SpatialTestFamily`,
  `Papers.arxiv_2112_04992.canonicalSpatialTestFamily`,
  `Papers.arxiv_2112_04992.tsum_two_zpow_neg_pnat`,
  `Papers.arxiv_2112_04992.exists_finset_tail_two_zpow_lt`.
- **Multiple configurations & metric**: `Papers.arxiv_2112_04992.MultiConfig`,
  `Papers.arxiv_2112_04992.multiGround`, `Papers.arxiv_2112_04992.multiWindow`,
  `Papers.arxiv_2112_04992.multiSum`, `Papers.arxiv_2112_04992.multiCardOn`,
  `Papers.arxiv_2112_04992.multiMultisetOn`, `Papers.arxiv_2112_04992.multiConfigDistPart`,
  `Papers.arxiv_2112_04992.multiConfigDist`, `Papers.arxiv_2112_04992.multiConfigDist_lt_one`.
- **Vague topology, convergence & Polish structure**:
  `Papers.arxiv_2112_04992.multiVagueTopology`,
  `Papers.arxiv_2112_04992.continuous_multiSum_compactlySupported`,
  `Papers.arxiv_2112_04992.topologicalSpace_multiConfig_eq_vague`,
  `Papers.arxiv_2112_04992.eventually_mult_eq_zero_on_compact`,
  `Papers.arxiv_2112_04992.eventually_multiCardOn_eq_of_isolating`,
  `Papers.arxiv_2112_04992.isGδ_simpleMultiConfigSet`.

## Source correspondence

`main.tex` (`arXiv:2112.04992v1`, Section 2.2 lines 461–533):
- Lines 463–492: `SimpleConfig`, `MultiConfig`, `multiGround`, `multiSum`,
  `multiVagueTopology`, `isGδ_simpleMultiConfigSet`.
- Lines 503–532: `SpatialTestFamily`, `canonicalSpatialTestFamily`,
  `multiWindow`, `multiConfigDistPart`, `multiConfigDist`, `topologicalSpace_multiConfig_eq_vague`,
  `CompleteSpace`, `SeparableSpace`, `PolishSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction CompactlySupported NNReal Topology

/-! ### Locally finite simple configurations `Γ` -/

/-- Locally finite simple configuration $\gamma \in \Gamma$ on a topological space $X$: a subset
meeting every compact set in finitely many points. -/
@[ext]
structure SimpleConfig (X : Type*) [TopologicalSpace X] where
  /-- Underlying set of occupied spatial locations. -/
  pts : Set X
  /-- Local finiteness on every compact subset of $X$. -/
  locallyFinite : ∀ ⦃K : Set X⦄, IsCompact K → (pts ∩ K).Finite

/-- Empty simple configuration $\varnothing \in \Gamma$. -/
instance (X : Type*) [TopologicalSpace X] : EmptyCollection (SimpleConfig X) :=
  ⟨⟨∅, fun _ _ ↦ by simp⟩⟩

/-- Default empty simple configuration. -/
instance (X : Type*) [TopologicalSpace X] : Inhabited (SimpleConfig X) := ⟨∅⟩

/-- Membership of a point $x \in X$ in a simple configuration $\gamma \in \Gamma$. -/
instance (X : Type*) [TopologicalSpace X] : Membership X (SimpleConfig X) :=
  ⟨fun γ x ↦ x ∈ γ.pts⟩

@[simp, grind =] theorem SimpleConfig.pts_empty (X : Type*) [TopologicalSpace X] :
    (∅ : SimpleConfig X).pts = ∅ := by rfl

@[simp, grind =] theorem SimpleConfig.mem_def {X : Type*} [TopologicalSpace X]
    (γ : SimpleConfig X) (x : X) : (x ∈ γ) ↔ x ∈ γ.pts := by rfl

/-- No point belongs to the empty simple configuration. -/
theorem SimpleConfig.not_mem_empty {X : Type*} [TopologicalSpace X] (x : X) :
    x ∉ (∅ : SimpleConfig X) := by simp

/-- Every locally finite subset of a locally compact Hausdorff space is closed. -/
theorem isClosed_of_locallyFinite {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {S : Set X} (hS : ∀ ⦃K : Set X⦄, IsCompact K → (S ∩ K).Finite) :
    IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨K, hK, hKx⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds x
  have hfin : IsClosed (S ∩ K) := (hS hK).isClosed
  refine Filter.mem_of_superset (Filter.inter_mem hKx (hfin.isOpen_compl.mem_nhds ?_)) ?_
  · exact fun ⟨hxS, _⟩ ↦ hx hxS
  · exact fun y ⟨hyK, hySK⟩ hyS ↦ hySK ⟨hyS, hyK⟩

/-- Every simple configuration in a locally compact Hausdorff space is a closed subset. -/
theorem SimpleConfig.isClosed_pts {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] (γ : SimpleConfig X) : IsClosed γ.pts :=
  isClosed_of_locallyFinite γ.locallyFinite

/-! ### Countable spatial test families `𝒱 ⊂ C_cs^+(X)` -/

/-- Sum of `2 ^ (-k)` over `k : ℕ+` equals `1`. -/
theorem tsum_two_zpow_neg_pnat : (∑' k : ℕ+, (2 : ℝ) ^ (-(k : ℕ) : ℤ)) = 1 := by
  let e : ℕ ≃ ℕ+ := ⟨fun n ↦ ⟨n + 1, Nat.succ_pos _⟩, fun k ↦ (k : ℕ) - 1,
    fun n ↦ Nat.add_sub_cancel n 1, fun k ↦ PNat.coe_inj.mp (Nat.sub_add_cancel k.pos)⟩
  rw [← e.tsum_eq]
  have hcongr : (fun n : ℕ ↦ (2 : ℝ) ^ (-((e n : ℕ+) : ℕ) : ℤ)) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n
    have hcoe : ((e n : ℕ+) : ℕ) = n + 1 := rfl
    rw [hcoe, Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast]
    norm_num; rw [one_div, inv_pow, mul_comm]
  rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Countable family $\mathcal{V} = \{v_s\}_{s \in \mathbb{N}} \subset C_{\mathrm{cs}}^+(X)$ of
spatial test functions taking values in $[0, 1)$, equipped with compact lower-bound cutoffs,
rational isolating bumps, and uniform approximation of nonnegative compactly supported continuous
functions. -/
@[ext]
structure SpatialTestFamily (X : Type*) [TopologicalSpace X] extends SpatialTestSeq X where
  /-- Every compact set admits a uniformly positive test function in the family. -/
  exists_ge_on_compact : ∀ ⦃K : Set X⦄, IsCompact K →
    ∃ s : ℕ+, ∃ c > 0, ∀ x ∈ K, c ≤ seq s x
  /-- Rational isolating bump inside any open neighborhood of a point. -/
  exists_bump : ∀ (x : X) {U : Set X}, IsOpen U → x ∈ U →
    ∃ (s : ℕ+) (q : ℚ) (W₁ W₂ : Set X),
      0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧ IsOpen W₁ ∧ IsOpen W₂ ∧
      x ∈ W₁ ∧ closure W₁ ⊆ W₂ ∧ IsCompact (closure W₂) ∧ closure W₂ ⊆ U ∧
      (∀ y ∈ W₁, seq s y = q) ∧ (∀ y ∉ W₂, seq s y = 0)
  /-- Uniform approximation of nonnegative compactly supported continuous functions inside a fixed
  compact support envelope. -/
  approx_nonneg : ∀ (g : C_c(X, ℝ)), (∀ x, 0 ≤ g x) →
    ∃ K : Set X, IsCompact K ∧ (∀ x ∉ K, g x = 0) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ (s : ℕ+) (c : ℝ), 0 ≤ c ∧
        (∀ x ∉ K, seq s x = 0) ∧ ∀ x, |g x - c * seq s x| ≤ ε

/-- Function coercion evaluating a `SpatialTestFamily` at index `s : ℕ+` and point `x : X`. -/
instance {X : Type*} [TopologicalSpace X] :
    CoeFun (SpatialTestFamily X) (fun _ ↦ ℕ+ → X → ℝ) :=
  ⟨fun V ↦ V.toSpatialTestSeq.seq⟩

/-- Evaluation of `V s` packaged as a compactly supported continuous map `C_c(X, ℝ)`. -/
def SpatialTestFamily.toCompactlySupported {X : Type*} [TopologicalSpace X]
    (V : SpatialTestFamily X) (s : ℕ+) : C_c(X, ℝ) :=
  ⟨⟨V s, V.continuous_seq s⟩, V.hasCompactSupport_seq s⟩

@[simp, grind =] theorem SpatialTestFamily.toCompactlySupported_apply {X : Type*}
    [TopologicalSpace X] (V : SpatialTestFamily X) (s : ℕ+) (x : X) :
    V.toCompactlySupported s x = V s x := by rfl

private lemma clamp_half_sub_le {a b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    |min (1 / 2) (max 0 a) - b| ≤ |a - b| := by
  rw [abs_le]
  have h1 := le_abs_self (a - b); have h2 := neg_le_abs (a - b)
  rcases le_total 0 a with ha0 | ha0
  · rw [max_eq_right ha0]
    rcases le_total a (1 / 2) with ha1 | ha1
    · rw [min_eq_right ha1]; constructor <;> linarith
    · rw [min_eq_left ha1]; constructor <;> linarith
  · rw [max_eq_left ha0, min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    constructor <;> linarith

private abbrev SpatialTestIdx (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :=
  ℕ ⊕ (TopologicalSpace.countableBasis X × TopologicalSpace.countableBasis X ×
    {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < 1}) ⊕ (ℕ × ℕ)

private def basisBumpUrysohn {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {W₁ W₂ : Set X} (hW₂ : IsOpen W₂) (hsub : closure W₁ ⊆ W₂) : C(X, ℝ) :=
  (exists_continuous_zero_one_of_isClosed hW₂.isClosed_compl isClosed_closure
    (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1 (hsub hx2))).choose

private lemma basisBumpUrysohn_spec {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {W₁ W₂ : Set X} (hW₂ : IsOpen W₂) (hsub : closure W₁ ⊆ W₂) :
    EqOn (basisBumpUrysohn hW₂ hsub) 0 W₂ᶜ ∧
      EqOn (basisBumpUrysohn hW₂ hsub) 1 (closure W₁) ∧
      ∀ x, basisBumpUrysohn hW₂ hsub x ∈ Set.Icc (0 : ℝ) 1 :=
  (exists_continuous_zero_one_of_isClosed hW₂.isClosed_compl isClosed_closure
    (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1 (hsub hx2))).choose_spec

/-- Canonical countable family $\mathcal{V} \subset C_{\mathrm{cs}}^+(X)$ on any locally compact
Polish space $X$. -/
def canonicalSpatialTestFamily (X : Type*) [TopologicalSpace X] [PolishSpace X]
    [LocallyCompactSpace X] : SpatialTestFamily X := by
  classical
  let E : CompactExhaustion X := CompactExhaustion.choice X
  have hψ_ex : ∀ n : ℕ, ∃ ψ : C(X, ℝ), EqOn ψ 0 (interior (E (n + 1)))ᶜ ∧
      EqOn ψ 1 (E n) ∧ ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    exists_continuous_zero_one_of_isClosed isOpen_interior.isClosed_compl (E.isClosed n)
      (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1 (E.subset_interior_succ n hx2))
  let ψ : ℕ → C(X, ℝ) := fun n ↦ (hψ_ex n).choose
  have hψ0 : ∀ n {x}, x ∉ interior (E (n + 1)) → ψ n x = 0 :=
    fun n {x} hx ↦ (hψ_ex n).choose_spec.1 hx
  have hψ1 : ∀ n {x}, x ∈ E n → ψ n x = 1 := fun n {x} hx ↦ (hψ_ex n).choose_spec.2.1 hx
  have hψ_mem : ∀ n x, ψ n x ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ (hψ_ex n).choose_spec.2.2
  have hψ_supp : ∀ n, HasCompactSupport (ψ n) := fun n ↦
    IsCompact.of_isClosed_subset (E.isCompact (n + 1)) (isClosed_tsupport _)
      (closure_minimal (fun x (hx : ψ n x ≠ 0) ↦
        by_contra fun hxE ↦ hx (hψ0 n fun hx_int ↦ hxE (interior_subset hx_int)))
        (E.isClosed (n + 1)))
  let piece2 : TopologicalSpace.countableBasis X × TopologicalSpace.countableBasis X ×
      {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < 1} → X → ℝ := fun ⟨W₁, W₂, q⟩ ↦
    if h : IsCompact (closure W₂.1) ∧ closure W₁.1 ⊆ W₂.1 then
      fun x ↦ (q.1 : ℝ) *
        basisBumpUrysohn (TopologicalSpace.isOpen_of_mem_countableBasis W₂.2) h.2 x
    else fun _ ↦ 0
  let denseFn : ℕ → C(X, ℝ) := TopologicalSpace.denseSeq C(X, ℝ)
  let evalIdx : SpatialTestIdx X → X → ℝ := fun idx ↦
    match idx with
    | Sum.inl n => fun x ↦ (1 / 2 : ℝ) * ψ n x
    | Sum.inr (Sum.inl b) => piece2 b
    | Sum.inr (Sum.inr ⟨n, m⟩) => fun x ↦ min (1 / 2) (max 0 (denseFn m x)) * ψ n x
  have hB_cnt : Countable (TopologicalSpace.countableBasis X) :=
    (TopologicalSpace.countable_countableBasis X).to_subtype
  have hIdx_ne : Nonempty (SpatialTestIdx X) := ⟨Sum.inl 0⟩
  let enumNat : ℕ → SpatialTestIdx X := (exists_surjective_nat (SpatialTestIdx X)).choose
  have henumNat : Function.Surjective enumNat :=
    (exists_surjective_nat (SpatialTestIdx X)).choose_spec
  let enumPNat : ℕ+ → SpatialTestIdx X := fun s ↦ enumNat ((s : ℕ) - 1)
  have henumPNat : Function.Surjective enumPNat := fun idx ↦ by
    obtain ⟨n, hn⟩ := henumNat idx
    exact ⟨⟨n + 1, Nat.succ_pos n⟩, by simpa [enumPNat] using hn⟩
  refine
    { seq := fun s ↦ evalIdx (enumPNat s)
      continuous_seq := fun s ↦ ?_
      hasCompactSupport_seq := fun s ↦ ?_
      seq_nonneg := fun s x ↦ ?_
      seq_lt_one := fun s x ↦ ?_
      exists_ge_on_compact := fun K hK ↦ ?_
      exists_bump := fun x U hU hxU ↦ ?_
      approx_nonneg := fun g hg_nn ↦ ?_ }
  · rcases enumPNat s with n | ⟨W₁, W₂, q⟩ | ⟨n, m⟩
    · exact continuous_const.mul (ψ n).continuous
    · dsimp only [evalIdx, piece2]; split_ifs with h
      · exact continuous_const.mul (basisBumpUrysohn _ _).continuous
      · exact continuous_const
    · exact (continuous_const.min (continuous_const.max (denseFn m).continuous)).mul
        (ψ n).continuous
  · rcases enumPNat s with n | ⟨W₁, W₂, q⟩ | ⟨n, m⟩
    · exact (hψ_supp n).mul_left
    · dsimp only [evalIdx, piece2]; split_ifs with h
      · have hW₂_o := TopologicalSpace.isOpen_of_mem_countableBasis W₂.2
        refine IsCompact.of_isClosed_subset h.1 (isClosed_tsupport _)
          (closure_minimal (fun x (hx : (q.1 : ℝ) * basisBumpUrysohn hW₂_o h.2 x ≠ 0) ↦
            by_contra fun hxW ↦ hx ?_) isClosed_closure)
        have h0 : basisBumpUrysohn hW₂_o h.2 x = 0 :=
          (basisBumpUrysohn_spec hW₂_o h.2).1 fun hx2 ↦ hxW (subset_closure hx2)
        rw [h0, mul_zero]
      · exact HasCompactSupport.zero
    · exact (hψ_supp n).mul_left
  · rcases enumPNat s with n | ⟨W₁, W₂, q⟩ | ⟨n, m⟩
    · exact mul_nonneg (by norm_num) (hψ_mem n x).1
    · dsimp only [evalIdx, piece2]; split_ifs with h
      · exact mul_nonneg q.2.1.le ((basisBumpUrysohn_spec _ _).2.2 x).1
      · exact le_rfl
    · exact mul_nonneg (le_min (by norm_num) (le_max_left 0 _)) (hψ_mem n x).1
  · rcases enumPNat s with n | ⟨W₁, W₂, q⟩ | ⟨n, m⟩
    · exact lt_of_le_of_lt (mul_le_of_le_one_right (by norm_num) (hψ_mem n x).2) (by norm_num)
    · dsimp only [evalIdx, piece2]; split_ifs with h
      · exact lt_of_le_of_lt (mul_le_of_le_one_right q.2.1.le
          ((basisBumpUrysohn_spec _ _).2.2 x).2) q.2.2
      · exact zero_lt_one
    · exact lt_of_le_of_lt (mul_le_mul (min_le_left _ _) (hψ_mem n x).2 (hψ_mem n x).1
        (by norm_num)) (by norm_num)
  · obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hK
    obtain ⟨s, hs⟩ := henumPNat (Sum.inl n)
    refine ⟨s, 1 / 2, by norm_num, fun x hx ↦ ?_⟩
    rw [hs]; dsimp only [evalIdx]; rw [hψ1 n (hn hx), mul_one]
  · have hBasis := TopologicalSpace.isBasis_countableBasis X
    obtain ⟨K₂, hK₂_cpt, hx_int₂, hK₂_sub⟩ := exists_compact_subset hU hxU
    obtain ⟨W₂_set, hW₂_mem, hxW₂, hW₂_sub⟩ :=
      hBasis.exists_subset_of_mem_open hx_int₂ isOpen_interior
    have hW₂_open := TopologicalSpace.isOpen_of_mem_countableBasis hW₂_mem
    have hW₂_cl_sub : closure W₂_set ⊆ K₂ :=
      closure_minimal (hW₂_sub.trans interior_subset) hK₂_cpt.isClosed
    have hW₂_cl_cpt : IsCompact (closure W₂_set) :=
      hK₂_cpt.of_isClosed_subset isClosed_closure hW₂_cl_sub
    obtain ⟨K₁, hK₁_cpt, hx_int₁, hK₁_sub⟩ := exists_compact_subset hW₂_open hxW₂
    obtain ⟨W₁_set, hW₁_mem, hxW₁, hW₁_sub⟩ :=
      hBasis.exists_subset_of_mem_open hx_int₁ isOpen_interior
    have hW₁_cl_sub : closure W₁_set ⊆ W₂_set :=
      (closure_minimal (hW₁_sub.trans interior_subset) hK₁_cpt.isClosed).trans hK₁_sub
    let W₁ : TopologicalSpace.countableBasis X := ⟨W₁_set, hW₁_mem⟩
    let W₂ : TopologicalSpace.countableBasis X := ⟨W₂_set, hW₂_mem⟩
    let q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < 1} := ⟨1 / 2, by norm_num, by norm_num⟩
    have hcond : IsCompact (closure W₂.1) ∧ closure W₁.1 ⊆ W₂.1 := ⟨hW₂_cl_cpt, hW₁_cl_sub⟩
    obtain ⟨s, hs⟩ := henumPNat (Sum.inr (Sum.inl (W₁, W₂, q)))
    refine ⟨s, q.1, W₁_set, W₂_set, q.2.1, q.2.2,
      TopologicalSpace.isOpen_of_mem_countableBasis hW₁_mem, hW₂_open, hxW₁, hW₁_cl_sub,
      hW₂_cl_cpt, hW₂_cl_sub.trans hK₂_sub, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hs]; simp only [evalIdx, piece2, hcond, and_self, ↓reduceDIte]
      have h1 : basisBumpUrysohn hW₂_open hcond.2 y = 1 :=
        (basisBumpUrysohn_spec hW₂_open hcond.2).2.1 (subset_closure hy)
      rw [h1, mul_one]
    · rw [hs]; simp only [evalIdx, piece2, hcond, and_self, ↓reduceDIte]
      have h0 : basisBumpUrysohn hW₂_open hcond.2 y = 0 :=
        (basisBumpUrysohn_spec hW₂_open hcond.2).1 hy
      rw [h0, mul_zero]
  · obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact g.hasCompactSupport
    refine ⟨E (n + 1), E.isCompact (n + 1), fun x hx ↦
      by_contra fun hxg ↦ hx (E.subset_succ n (hn (subset_tsupport g hxg))), fun {ε} hε ↦ ?_⟩
    obtain ⟨B, hB⟩ := (g.hasCompactSupport.image g.continuous).isBounded.exists_norm_le
    let c : ℝ := 2 * max B 0 + 1
    have hc_pos : 0 < c := by positivity
    have hg_le_half : ∀ x, g x / c ≤ 1 / 2 := fun x ↦ by
      rw [div_le_iff₀ hc_pos]
      by_cases hx : g x = 0
      · rw [hx]; positivity
      · have hxB : |g x| ≤ B := by
          simpa [Real.norm_eq_abs] using hB (g x) ⟨x, subset_tsupport g hx, rfl⟩
        have : g x ≤ max B 0 := (le_abs_self _).trans (hxB.trans (le_max_left B 0))
        dsimp [c]; linarith
    let f : C(X, ℝ) := ⟨fun x ↦ g x / c, g.continuous.div_const c⟩
    have hK_cpt : CompactSpace (E (n + 1)) := isCompact_iff_compactSpace.mp (E.isCompact (n + 1))
    let U : Set C(X, ℝ) :=
      ContinuousMap.restrict (E (n + 1)) ⁻¹' Metric.ball (f.restrict (E (n + 1))) (ε / c)
    obtain ⟨m, hm⟩ := DenseRange.exists_mem_open (TopologicalSpace.denseRange_denseSeq C(X, ℝ))
      (Metric.isOpen_ball.preimage (ContinuousMap.continuous_restrict (E (n + 1))))
      ⟨f, Metric.mem_ball_self (div_pos hε hc_pos)⟩
    obtain ⟨s, hs⟩ := henumPNat (Sum.inr (Sum.inr (n, m)))
    refine ⟨s, c, hc_pos.le, fun x hx ↦ ?_, fun x ↦ ?_⟩
    · rw [hs]; dsimp only [evalIdx]
      rw [hψ0 n fun hx_int ↦ hx (interior_subset hx_int), mul_zero]
    · rw [hs]; dsimp only [evalIdx]
      have hg_eq : g x = c * f x * ψ n x := by
        by_cases hxg : g x = 0
        · simp [f, hxg]
        · rw [hψ1 n (hn (subset_tsupport g hxg)), mul_one]; dsimp [f]; field_simp
      by_cases hxE : x ∈ E (n + 1)
      · have hdist : |denseFn m x - f x| ≤ ε / c := by
          have h1 := (ContinuousMap.dist_apply_le_dist (f := (denseFn m).restrict (E (n + 1)))
            (g := f.restrict (E (n + 1))) ⟨x, hxE⟩).trans (Metric.mem_ball.mp hm).le
          simpa [Real.dist_eq] using h1
        have hclamp : |min (1 / 2) (max 0 (denseFn m x)) - f x| ≤ ε / c :=
          (clamp_half_sub_le (div_nonneg (hg_nn x) hc_pos.le) (hg_le_half x)).trans hdist
        rw [hg_eq, show c * f x * ψ n x - c * (min (1 / 2) (max 0 (denseFn m x)) * ψ n x) =
            -(c * (min (1 / 2) (max 0 (denseFn m x)) - f x) * ψ n x) by ring,
          abs_neg, abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_nonneg (hψ_mem n x).1]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hclamp hc_pos.le) (hψ_mem n x).2
          (hψ_mem n x).1 (by positivity)).trans_eq (by field_simp)
      · rw [hg_eq, hψ0 n fun hx_int ↦ hxE (interior_subset hx_int)]; simp [hε.le]

/-- Default `SpatialTestFamily X` instance on a locally compact Polish space. -/
instance (X : Type*) [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X] :
    Inhabited (SpatialTestFamily X) :=
  ⟨canonicalSpatialTestFamily X⟩

/-! ### Multiple configurations `Γ̆` -/

/-- Locally finite multiple configuration $\breve{\gamma} \in \breve{\Gamma}$ on $X$, parametrized
by the spatial test family `V : SpatialTestFamily X`. -/
@[ext]
structure MultiConfig {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X) where
  /-- Multiplicity $n_{\breve{\gamma}}(x) \in \mathbb{N}_0$ at location $x \in X$. -/
  mult : X → ℕ
  /-- Local finiteness: each compact set contains only finitely many occupied sites. -/
  locallyFinite : ∀ ⦃K : Set X⦄, IsCompact K → ({x ∈ K | mult x ≠ 0}).Finite

/-- Empty multiple configuration $\varnothing \in \breve{\Gamma}$. -/
instance {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X) :
    EmptyCollection (MultiConfig V) :=
  ⟨⟨fun _ ↦ 0, fun _ _ ↦ by simp⟩⟩

/-- Default empty multiple configuration. -/
instance {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X) :
    Inhabited (MultiConfig V) := ⟨∅⟩

@[simp, grind =] theorem MultiConfig.mult_empty {X : Type*} [TopologicalSpace X]
    (V : SpatialTestFamily X) (x : X) : (∅ : MultiConfig V).mult x = 0 := by rfl

/-- Ground simple configuration $p(\breve{\gamma})$ of a multiple configuration. -/
def multiGround {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    (γ : MultiConfig V) : SimpleConfig X where
  pts := {x : X | γ.mult x ≠ 0}
  locallyFinite _ hK := (γ.locallyFinite hK).subset fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1⟩

/-- Definitional unfolding of `multiGround`. -/
theorem multiGround_pts {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    (γ : MultiConfig V) : (multiGround γ).pts = {x : X | γ.mult x ≠ 0} := by rfl

@[simp, grind =] theorem mem_multiGround_pts {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} (γ : MultiConfig V) (x : X) :
    x ∈ (multiGround γ).pts ↔ γ.mult x ≠ 0 := by rfl

/-- Membership in `multiGround γ` characterizes positive multiplicity. -/
theorem mem_multiGround_iff {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} (γ : MultiConfig V) (x : X) :
    x ∈ multiGround γ ↔ γ.mult x ≠ 0 := by rfl

@[simp, grind =] theorem multiGround_empty {X : Type*} [TopologicalSpace X]
    (V : SpatialTestFamily X) : multiGround (∅ : MultiConfig V) = ∅ := by
  ext x; simp [multiGround_pts]

/-- Window restriction $\breve{\gamma} \cap \Lambda$ of a multiple configuration to $\Lambda$. -/
def multiWindow {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    (Λ : Set X) (γ : MultiConfig V) : MultiConfig V where
  mult x := by classical exact if x ∈ Λ then γ.mult x else 0
  locallyFinite _ hK := (γ.locallyFinite hK).subset fun x ⟨hxK, hne⟩ ↦
    ⟨hxK, fun h0 ↦ by classical simp [h0] at hne⟩

@[simp, grind =] theorem multiWindow_mult_of_mem {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} {Λ : Set X} (γ : MultiConfig V) {x : X} (hx : x ∈ Λ) :
    (multiWindow Λ γ).mult x = γ.mult x := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp, grind =] theorem multiWindow_mult_of_not_mem {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} {Λ : Set X} (γ : MultiConfig V) {x : X} (hx : x ∉ Λ) :
    (multiWindow Λ γ).mult x = 0 := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

@[simp, grind =] theorem multiWindow_empty {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} (Λ : Set X) :
    multiWindow Λ (∅ : MultiConfig V) = ∅ := by
  ext x; by_cases hx : x ∈ Λ <;> simp [hx]

/-- Pairing $\sum_{x \in \breve{\gamma}} g(x) = \sum_{x \in p(\breve{\gamma})} n(x) g(x)$ of a
multiple configuration against $g : X \to \mathbb{R}$. -/
def multiSum {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    (γ : MultiConfig V) (g : X → ℝ) : ℝ :=
  ∑' x : X, (γ.mult x : ℝ) * g x

/-- Definitional unfolding of `multiSum`. -/
theorem multiSum_def {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    (γ : MultiConfig V) (g : X → ℝ) :
    multiSum γ g = ∑' x : X, (γ.mult x : ℝ) * g x := by rfl

@[simp, grind =] theorem multiSum_empty {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} (g : X → ℝ) :
    multiSum (∅ : MultiConfig V) g = 0 := by simp [multiSum_def]

@[simp, grind =] theorem multiSum_zero {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} (γ : MultiConfig V) :
    multiSum γ (fun _ ↦ 0) = 0 := by simp [multiSum_def]

/-- Nonnegativity of `multiSum` for nonnegative test functions. -/
theorem multiSum_nonneg {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    (γ : MultiConfig V) {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ multiSum γ g :=
  tsum_nonneg fun x ↦ mul_nonneg (Nat.cast_nonneg _) (hg x)

/-- Finite-sum evaluation of `multiSum` whenever `g` vanishes outside a compact set `K`. -/
theorem multiSum_eq_sum_of_support_subset_compact {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} (γ : MultiConfig V) {g : X → ℝ} {K : Set X} (hK : IsCompact K)
    (hg : ∀ x ∉ K, g x = 0) :
    multiSum γ g = ∑ x ∈ (γ.locallyFinite hK).toFinset, (γ.mult x : ℝ) * g x := by
  rw [multiSum_def]; refine tsum_eq_sum fun x hx ↦ ?_
  rw [Set.Finite.mem_toFinset] at hx
  by_cases hxK : x ∈ K
  · simp [show γ.mult x = 0 from by_contra fun hne ↦ hx ⟨hxK, hne⟩]
  · simp [hg x hxK]

/-- Total particle count of $\breve{\gamma}$ inside a compact set $K$. -/
def multiCardOn {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    (K : Set X) (hK : IsCompact K) (γ : MultiConfig V) : ℕ :=
  ∑ x ∈ (γ.locallyFinite hK).toFinset, γ.mult x

/-- Definitional unfolding of `multiCardOn`. -/
theorem multiCardOn_def {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    (K : Set X) (hK : IsCompact K) (γ : MultiConfig V) :
    multiCardOn K hK γ = ∑ x ∈ (γ.locallyFinite hK).toFinset, γ.mult x := by rfl

/-- Finite multiset of particle locations of $\breve{\gamma}$ inside a compact set $K$. -/
def multiMultisetOn {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    (K : Set X) (hK : IsCompact K) (γ : MultiConfig V) : Multiset X :=
  (γ.locallyFinite hK).toFinset.val.bind fun x ↦ Multiset.replicate (γ.mult x) x

/-- Every element of `multiMultisetOn K hK γ` belongs to `K`. -/
theorem mem_multiMultisetOn_imp {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    {K : Set X} {hK : IsCompact K} {γ : MultiConfig V} {x : X}
    (hx : x ∈ multiMultisetOn K hK γ) : x ∈ K := by
  rcases Multiset.mem_bind.mp hx with ⟨y, hy, hrep⟩
  rw [Multiset.eq_of_mem_replicate hrep]
  exact ((Set.Finite.mem_toFinset _).mp (Finset.mem_def.mpr hy)).1

/-- Cardinality of `multiMultisetOn K hK γ` equals `multiCardOn K hK γ`. -/
@[simp] theorem card_multiMultisetOn {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    (K : Set X) (hK : IsCompact K) (γ : MultiConfig V) :
    (multiMultisetOn K hK γ).card = multiCardOn K hK γ := by
  rw [multiMultisetOn, Multiset.card_bind, multiCardOn_def, Finset.sum_eq_multiset_sum]
  congr 2; ext x; simp

/-- Particle-enumeration sum identity on a compact support envelope $K$. -/
theorem sum_map_multiMultisetOn {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    (K : Set X) (hK : IsCompact K) (γ : MultiConfig V) {g : X → ℝ} (hg : ∀ x ∉ K, g x = 0) :
    ((multiMultisetOn K hK γ).map g).sum = multiSum γ g := by
  rw [multiSum_eq_sum_of_support_subset_compact γ hK hg, multiMultisetOn,
    Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
  congr 2; ext x; simp

/-- Bound on $|\sum_{x \in \breve{\gamma}} g(x)|$ via `multiCardOn` when `g` vanishes outside
`K`. -/
theorem abs_multiSum_le_multiCardOn_mul {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} (γ : MultiConfig V) {g : X → ℝ} {K : Set X} (hK : IsCompact K)
    (hg : ∀ x ∉ K, g x = 0) {C : ℝ} (hbound : ∀ x ∈ K, |g x| ≤ C) :
    |multiSum γ g| ≤ (multiCardOn K hK γ : ℝ) * C := by
  rw [multiSum_eq_sum_of_support_subset_compact γ hK hg, multiCardOn_def, Nat.cast_sum,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hbound x ((Set.Finite.mem_toFinset _).mp hx).1)
    (Nat.cast_nonneg _)

/-- Upper bound on `multiCardOn K hK γ` from a compactly supported nonnegative function bounded
below by `c > 0` on `K`. -/
theorem multiCardOn_le_of_ge_on_compact {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} (γ : MultiConfig V) {K : Set X} (hK : IsCompact K)
    {g : X → ℝ} (hg_supp : HasCompactSupport g) (hg_nn : ∀ x, 0 ≤ g x) {c : ℝ} (hc : 0 < c)
    (hge : ∀ x ∈ K, c ≤ g x) :
    (multiCardOn K hK γ : ℝ) ≤ multiSum γ g / c := by
  have hKL : IsCompact (K ∪ tsupport g) := hK.union hg_supp
  rw [le_div_iff₀ hc, multiCardOn_def, Nat.cast_sum, Finset.sum_mul,
    multiSum_eq_sum_of_support_subset_compact γ hKL fun x hx ↦
      by_contra fun hne ↦ hx (Or.inr (subset_tsupport g hne))]
  have hsub_fin : (γ.locallyFinite hK).toFinset ⊆ (γ.locallyFinite hKL).toFinset := fun x hx ↦ by
    rcases (Set.Finite.mem_toFinset _).mp hx with ⟨hxK, hxm⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨Or.inl hxK, hxm⟩
  calc ∑ x ∈ (γ.locallyFinite hK).toFinset, (γ.mult x : ℝ) * c
      ≤ ∑ x ∈ (γ.locallyFinite hK).toFinset, (γ.mult x : ℝ) * g x :=
        Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
          (hge x ((Set.Finite.mem_toFinset _).mp hx).1) (Nat.cast_nonneg _)
    _ ≤ ∑ x ∈ (γ.locallyFinite hKL).toFinset, (γ.mult x : ℝ) * g x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun x _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (hg_nn x)

/-- Linearity of `multiSum` for differences of functions vanishing outside a common compact set. -/
theorem multiSum_sub_of_support_subset_compact {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} (γ : MultiConfig V) {g₁ g₂ : X → ℝ} {K : Set X} (hK : IsCompact K)
    (hg₁ : ∀ x ∉ K, g₁ x = 0) (hg₂ : ∀ x ∉ K, g₂ x = 0) :
    multiSum γ (fun x ↦ g₁ x - g₂ x) = multiSum γ g₁ - multiSum γ g₂ := by
  rw [multiSum_eq_sum_of_support_subset_compact γ hK fun x hx ↦ by simp [hg₁ x hx, hg₂ x hx],
    multiSum_eq_sum_of_support_subset_compact γ hK hg₁,
    multiSum_eq_sum_of_support_subset_compact γ hK hg₂, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar multiplication of `multiSum`. -/
theorem multiSum_const_mul {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    (γ : MultiConfig V) (c : ℝ) (g : X → ℝ) :
    multiSum γ (fun x ↦ c * g x) = c * multiSum γ g := by
  simp_rw [multiSum_def, show ∀ x, (γ.mult x : ℝ) * (c * g x) = c * ((γ.mult x : ℝ) * g x)
    from fun _ ↦ by ring, tsum_mul_left]

/-! ### Metric `d` and vague topology on `MultiConfig V` -/

/-- Coordinate pseudometric $d_s(\breve{\gamma}, \breve{\gamma}') =
|\sum_{x \in \breve{\gamma}} v_s(x) - \sum_{x \in \breve{\gamma}'} v_s(x)|$. -/
def multiConfigDistPart {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X)
    (s : ℕ+) (γ γ' : MultiConfig V) : ℝ :=
  |multiSum γ (V s) - multiSum γ' (V s)|

/-- Definitional unfolding of `multiConfigDistPart`. -/
theorem multiConfigDistPart_def {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X)
    (s : ℕ+) (γ γ' : MultiConfig V) :
    multiConfigDistPart V s γ γ' = |multiSum γ (V s) - multiSum γ' (V s)| := by rfl

/-- Summability of the defining series for `multiConfigDist`. -/
theorem summable_multiConfigDist {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X)
    (γ γ' : MultiConfig V) :
    Summable fun s : ℕ+ ↦ (2 : ℝ) ^ (-(s : ℕ) : ℤ) *
      (multiConfigDistPart V s γ γ' / (1 + multiConfigDistPart V s γ γ')) := by
  refine Summable.of_nonneg_of_le (fun s ↦ ?_) (fun s ↦ ?_) summable_two_zpow_neg_pnat
  · have : 0 ≤ multiConfigDistPart V s γ γ' := abs_nonneg _; positivity
  · have : 0 ≤ multiConfigDistPart V s γ γ' := abs_nonneg _
    exact mul_le_of_le_one_right (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity))

/-- Series metric $d(\breve{\gamma}, \breve{\gamma}')$ on `MultiConfig V`. -/
def multiConfigDist {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X)
    (γ γ' : MultiConfig V) : ℝ :=
  ∑' s : ℕ+, (2 : ℝ) ^ (-(s : ℕ) : ℤ) *
    (multiConfigDistPart V s γ γ' / (1 + multiConfigDistPart V s γ γ'))

/-- Definitional unfolding of `multiConfigDist`. -/
theorem multiConfigDist_def {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X)
    (γ γ' : MultiConfig V) :
    multiConfigDist V γ γ' = ∑' s : ℕ+, (2 : ℝ) ^ (-(s : ℕ) : ℤ) *
      (multiConfigDistPart V s γ γ' / (1 + multiConfigDistPart V s γ γ')) := by rfl

/-- Strict upper bound `multiConfigDist V γ γ' < 1` for all configurations. -/
theorem multiConfigDist_lt_one {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X)
    (γ γ' : MultiConfig V) : multiConfigDist V γ γ' < 1 := by
  rw [multiConfigDist_def]
  conv_rhs => rw [← tsum_two_zpow_neg_pnat]
  refine Summable.tsum_lt_tsum (i := 1) (fun s ↦ ?_) ?_
    (summable_multiConfigDist V γ γ') summable_two_zpow_neg_pnat
  · have : 0 ≤ multiConfigDistPart V s γ γ' := abs_nonneg _
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  · have : 0 ≤ multiConfigDistPart V 1 γ γ' := abs_nonneg _
    have hlt : multiConfigDistPart V 1 γ γ' / (1 + multiConfigDistPart V 1 γ γ') < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    exact mul_lt_of_lt_one_right (by positivity) hlt

private lemma le_multiConfigDist_term {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X)
    (s : ℕ+) (γ γ' : MultiConfig V) :
    (2 : ℝ) ^ (-(s : ℕ) : ℤ) *
      (multiConfigDistPart V s γ γ' / (1 + multiConfigDistPart V s γ γ')) ≤
      multiConfigDist V γ γ' :=
  (summable_multiConfigDist V γ γ').le_tsum s fun t _ ↦ by
    have : 0 ≤ multiConfigDistPart V t γ γ' := abs_nonneg _; positivity

/-- Coordinate bound from `multiConfigDist`: if `multiConfigDist V γ γ'` is small, then
`multiConfigDistPart V s γ γ' < ε`. -/
theorem multiConfigDistPart_lt_of_dist_lt {X : Type*} [TopologicalSpace X]
    (V : SpatialTestFamily X) (s : ℕ+) {γ γ' : MultiConfig V} {ε : ℝ} (hε : 0 < ε)
    (h : multiConfigDist V γ γ' < (2 : ℝ) ^ (-(s : ℕ) : ℤ) * (ε / (1 + ε))) :
    multiConfigDistPart V s γ γ' < ε := by
  have h1 := lt_of_le_of_lt (le_multiConfigDist_term V s γ γ') h
  have h2 : multiConfigDistPart V s γ γ' / (1 + multiConfigDistPart V s γ γ') < ε / (1 + ε) :=
    lt_of_mul_lt_mul_left h1 (by positivity)
  have hd : 0 ≤ multiConfigDistPart V s γ γ' := abs_nonneg _
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h2
  linarith

/-- Metric space structure on `MultiConfig V` over a locally compact Hausdorff space. -/
instance {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (V : SpatialTestFamily X) : MetricSpace (MultiConfig V) where
  dist := multiConfigDist V
  dist_self γ := by simp [multiConfigDist_def, multiConfigDistPart_def]
  dist_comm γ γ' := by
    simp only [multiConfigDist_def, multiConfigDistPart_def]; congr 1 with s; rw [abs_sub_comm]
  dist_triangle a b c := by
    simp only [multiConfigDist_def]
    refine ((summable_multiConfigDist V a c).tsum_le_tsum (fun s ↦ ?_)
      ((summable_multiConfigDist V a b).add (summable_multiConfigDist V b c))).trans_eq
      ((summable_multiConfigDist V a b).tsum_add (summable_multiConfigDist V b c))
    have hfrac := div_one_add_le_add (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
      (show multiConfigDistPart V s a c ≤
          multiConfigDistPart V s a b + multiConfigDistPart V s b c from abs_sub_le _ _ _)
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  eq_of_dist_eq_zero {γ γ'} h := by
    ext x; by_contra hne
    obtain ⟨K, hK, hKx⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds x
    let F : Set X := ({y ∈ K | γ.mult y ≠ 0} ∪ {y ∈ K | γ'.mult y ≠ 0}) \ {x}
    have hF_fin : F.Finite := ((γ.locallyFinite hK).union (γ'.locallyFinite hK)).sdiff
    have hU_open : IsOpen (interior K \ F) := isOpen_interior.sdiff hF_fin.isClosed
    have hxU : x ∈ interior K \ F := ⟨mem_interior_iff_mem_nhds.mpr hKx, fun ⟨_, hnx⟩ ↦ hnx rfl⟩
    obtain ⟨s, q, W₁, W₂, hq0, _, _, _, hxW₁, hW₁_sub, hW₂_cl, hW₂_sub, hVs1, hVs0⟩ :=
      V.exists_bump x hU_open hxU
    have hx_cl₂ : x ∈ closure W₂ := subset_closure (hW₁_sub (subset_closure hxW₁))
    have hsum : ∀ β : MultiConfig V, (∀ y ∈ K, y ≠ x → y ∈ interior K \ F → β.mult y = 0) →
        multiSum β (V s) = (β.mult x : ℝ) * (q : ℝ) := fun β hβ ↦ by
      rw [multiSum_eq_sum_of_support_subset_compact β hW₂_cl fun y hy ↦
        hVs0 y fun hy2 ↦ hy (subset_closure hy2)]
      by_cases hx_mem : x ∈ (β.locallyFinite hW₂_cl).toFinset
      · rw [Finset.sum_eq_single x (fun y hy hyx ↦ ?_) (fun hnx ↦ absurd hx_mem hnx), hVs1 x hxW₁]
        have hyU : y ∈ interior K \ F := hW₂_sub ((Set.Finite.mem_toFinset _).mp hy).1
        simp [hβ y (interior_subset hyU.1) hyx hyU]
      · have hx0 : β.mult x = 0 := by_contra fun hmx ↦ hx_mem
          ((Set.Finite.mem_toFinset _).mpr ⟨hx_cl₂, hmx⟩)
        rw [hx0, Nat.cast_zero, zero_mul]
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        by_cases hyx : y = x
        · subst hyx; simp [hx0]
        · have hyU : y ∈ interior K \ F := hW₂_sub ((Set.Finite.mem_toFinset _).mp hy).1
          simp [hβ y (interior_subset hyU.1) hyx hyU]
    have hγ_sum := hsum γ fun y hyK hyx ⟨_, hyF⟩ ↦
      by_contra fun hm ↦ hyF ⟨Or.inl ⟨hyK, hm⟩, hyx⟩
    have hγ'_sum := hsum γ' fun y hyK hyx ⟨_, hyF⟩ ↦
      by_contra fun hm ↦ hyF ⟨Or.inr ⟨hyK, hm⟩, hyx⟩
    have hpart0 : multiConfigDistPart V s γ γ' = 0 := le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ by
        rw [zero_add]
        exact (multiConfigDistPart_lt_of_dist_lt V s hε (by rw [h]; positivity)).le)
      (abs_nonneg _)
    rw [multiConfigDistPart_def, hγ_sum, hγ'_sum, abs_eq_zero, sub_eq_zero] at hpart0
    exact hne (Nat.cast_injective (mul_right_cancel₀ hq0.ne' hpart0))

/-- Definitional formula for `dist` on `MultiConfig V`. -/
theorem multiConfig_dist_def {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] (V : SpatialTestFamily X) (γ γ' : MultiConfig V) :
    dist γ γ' = multiConfigDist V γ γ' := by rfl

/-- Weak-hash (vague) topology on `MultiConfig V` induced by evaluation against `C_c(X, ℝ)`. -/
@[instance_reducible]
def multiVagueTopology {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X) :
    TopologicalSpace (MultiConfig V) :=
  TopologicalSpace.induced (fun (γ : MultiConfig V) (g : C_c(X, ℝ)) ↦ multiSum γ g) inferInstance

private def ccPosPart {X : Type*} [TopologicalSpace X] (g : C_c(X, ℝ)) : C_c(X, ℝ) where
  toFun x := max (g x) 0
  continuous_toFun := g.continuous.max continuous_const
  hasCompactSupport' := IsCompact.of_isClosed_subset g.hasCompactSupport (isClosed_tsupport _)
    (closure_mono fun _ hx h0 ↦ hx (by simp [h0]))

private def ccNegPart {X : Type*} [TopologicalSpace X] (g : C_c(X, ℝ)) : C_c(X, ℝ) where
  toFun x := max (-g x) 0
  continuous_toFun := g.continuous.neg.max continuous_const
  hasCompactSupport' := IsCompact.of_isClosed_subset g.hasCompactSupport (isClosed_tsupport _)
    (closure_mono fun _ hx h0 ↦ hx (by simp [h0]))

@[simp] private lemma ccPosPart_apply {X : Type*} [TopologicalSpace X] (g : C_c(X, ℝ)) (x : X) :
    ccPosPart g x = max (g x) 0 := rfl

@[simp] private lemma ccNegPart_apply {X : Type*} [TopologicalSpace X] (g : C_c(X, ℝ)) (x : X) :
    ccNegPart g x = max (-g x) 0 := rfl

private lemma multiSum_eq_pos_sub_neg {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    (γ : MultiConfig V) (g : C_c(X, ℝ)) :
    multiSum γ g = multiSum γ (ccPosPart g) - multiSum γ (ccNegPart g) := by
  rw [← multiSum_sub_of_support_subset_compact γ g.hasCompactSupport
    (fun x hx ↦ by rw [ccPosPart_apply, image_eq_zero_of_notMem_tsupport hx, max_self])
    (fun x hx ↦ by rw [ccNegPart_apply, image_eq_zero_of_notMem_tsupport hx, neg_zero, max_self])]
  congr 1; ext x; rw [ccPosPart_apply, ccNegPart_apply]
  rcases le_total 0 (g x) with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
  · rw [max_eq_right hx, max_eq_left (by linarith)]; ring

private lemma exists_approx_multiSum_nonneg {X : Type*} [TopologicalSpace X]
    (V : SpatialTestFamily X) (g : C_c(X, ℝ)) (hg : ∀ x, 0 ≤ g x) :
    ∃ (s₀ : ℕ+) (c₀ : ℝ), 0 < c₀ ∧ ∀ {M ε : ℝ}, 0 < M → 0 < ε →
      ∃ (s : ℕ+) (c : ℝ), 0 ≤ c ∧ ∀ β : MultiConfig V, multiSum β (V s₀) ≤ c₀ * M →
        |multiSum β g - c * multiSum β (V s)| ≤ ε := by
  obtain ⟨K, hK, hgK, happrox⟩ := V.approx_nonneg g hg
  obtain ⟨s₀, c₀, hc₀_pos, hge₀⟩ := V.exists_ge_on_compact hK
  refine ⟨s₀, c₀, hc₀_pos, fun {M ε} hM hε ↦ ?_⟩
  obtain ⟨s, c, hc_nn, hsK, h_err⟩ := happrox (ε := ε / M) (div_pos hε hM)
  refine ⟨s, c, hc_nn, fun β hβ ↦ ?_⟩
  have hcard : (multiCardOn K hK β : ℝ) ≤ M :=
    (multiCardOn_le_of_ge_on_compact β hK (V.hasCompactSupport_seq s₀) (V.seq_nonneg s₀) hc₀_pos
      hge₀).trans ((div_le_iff₀ hc₀_pos).mpr (by linarith))
  rw [← multiSum_const_mul, ← multiSum_sub_of_support_subset_compact β hK hgK
    (fun x hx ↦ by simp [hsK x hx])]
  calc |multiSum β (fun x ↦ g x - c * V s x)|
      ≤ (multiCardOn K hK β : ℝ) * (ε / M) :=
        abs_multiSum_le_multiCardOn_mul β hK (fun x hx ↦ by simp [hgK x hx, hsK x hx])
          fun x _ ↦ h_err x
    _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma continuous_multiSum_nonneg {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] (V : SpatialTestFamily X) (g : C_c(X, ℝ)) (hg : ∀ x, 0 ≤ g x) :
    Continuous fun γ : MultiConfig V ↦ multiSum γ g := by
  rw [continuous_iff_continuousAt]; intro γ₀
  obtain ⟨s₀, c₀, hc₀_pos, happrox⟩ := exists_approx_multiSum_nonneg V g hg
  let M : ℝ := (multiSum γ₀ (V s₀) + 1) / c₀ + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ multiSum γ₀ (V s₀) := multiSum_nonneg γ₀ (V.seq_nonneg s₀)
    dsimp [M]; positivity
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨s, c, hc_nn, herr⟩ := happrox hM_pos (ε := ε / 4) (by linarith)
  let δ : ℝ := ε / (2 * (c + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let r₀ : ℝ := (2 : ℝ) ^ (-(s₀ : ℕ) : ℤ) * ((1 : ℝ) / (1 + 1))
  let r₁ : ℝ := (2 : ℝ) ^ (-(s : ℕ) : ℤ) * (δ / (1 + δ))
  refine ⟨min r₀ r₁, lt_min (by dsimp [r₀]; positivity) (by dsimp [r₁]; positivity),
    fun {γ} hdist ↦ ?_⟩
  rw [multiConfig_dist_def, lt_min_iff] at hdist
  have hd₀ := multiConfigDistPart_lt_of_dist_lt V s₀ zero_lt_one hdist.1
  have hd₁ := multiConfigDistPart_lt_of_dist_lt V s hδ_pos hdist.2
  have hγ_le : multiSum γ (V s₀) ≤ c₀ * M := by
    rw [multiConfigDistPart_def] at hd₀
    have : multiSum γ (V s₀) ≤ multiSum γ₀ (V s₀) + 1 := by linarith [(abs_lt.mp hd₀).2]
    dsimp [M]; nlinarith [mul_div_cancel₀ (multiSum γ₀ (V s₀) + 1) hc₀_pos.ne']
  have hγ₀_le : multiSum γ₀ (V s₀) ≤ c₀ * M := by
    dsimp [M]; nlinarith [mul_div_cancel₀ (multiSum γ₀ (V s₀) + 1) hc₀_pos.ne']
  have h1 := herr γ hγ_le; have h2 := herr γ₀ hγ₀_le
  rw [abs_sub_comm (multiSum γ₀ g)] at h2
  have hmid : |c * multiSum γ (V s) - c * multiSum γ₀ (V s)| < ε / 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc_nn, ← multiConfigDistPart_def]
    calc c * multiConfigDistPart V s γ γ₀
        ≤ (c + 1) * multiConfigDistPart V s γ γ₀ :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (c + 1) * δ := mul_lt_mul_of_pos_left hd₁ (by positivity)
      _ = ε / 2 := by dsimp [δ]; field_simp
  rw [Real.dist_eq]
  linarith [abs_sub_le (multiSum γ g) (c * multiSum γ (V s)) (multiSum γ₀ g),
    abs_sub_le (c * multiSum γ (V s)) (c * multiSum γ₀ (V s)) (multiSum γ₀ g)]

/-- Pairing `γ ↦ multiSum γ g` is continuous on `MultiConfig V` for every `g : C_c(X, ℝ)`. -/
@[continuity, fun_prop]
theorem continuous_multiSum_compactlySupported {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] (V : SpatialTestFamily X) (g : C_c(X, ℝ)) :
    Continuous fun γ : MultiConfig V ↦ multiSum γ g :=
  ((continuous_multiSum_nonneg V (ccPosPart g) fun _ ↦ le_max_right _ _).sub
    (continuous_multiSum_nonneg V (ccNegPart g) fun _ ↦ le_max_right _ _)).congr
    fun γ ↦ (multiSum_eq_pos_sub_neg γ g).symm

private structure VagueMulti {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X) where
  toMulti : MultiConfig V

private instance {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X) :
    TopologicalSpace (VagueMulti V) :=
  TopologicalSpace.induced (fun (a : VagueMulti V) (g : C_c(X, ℝ)) ↦ multiSum a.toMulti g)
    inferInstance

private lemma continuous_toMulti_vague_to_metric {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] (V : SpatialTestFamily X) :
    Continuous (VagueMulti.toMulti : VagueMulti V → MultiConfig V) := by
  have hdist_cont : ∀ γ₀ : MultiConfig V,
      Continuous fun a : VagueMulti V ↦ dist a.toMulti γ₀ := fun γ₀ ↦ by
    simp_rw [multiConfig_dist_def, multiConfigDist_def]
    refine continuous_tsum (fun s ↦ ?_) summable_two_zpow_neg_pnat fun s a ↦ ?_
    · have heval : Continuous fun a : VagueMulti V ↦ multiSum a.toMulti (V s) := by
        change Continuous fun a : VagueMulti V ↦
          multiSum a.toMulti (V.toCompactlySupported s)
        exact (continuous_apply (V.toCompactlySupported s)).comp
          (continuous_induced_dom (t := Pi.topologicalSpace)
            (f := fun (a : VagueMulti V) (g : C_c(X, ℝ)) ↦ multiSum a.toMulti g))
      have hpart : Continuous fun a : VagueMulti V ↦ multiConfigDistPart V s a.toMulti γ₀ :=
        (heval.sub continuous_const).abs
      exact continuous_const.mul (hpart.div (continuous_const.add hpart) fun a ↦ by
        have : 0 ≤ multiConfigDistPart V s a.toMulti γ₀ := abs_nonneg _; positivity)
    · have : 0 ≤ multiConfigDistPart V s a.toMulti γ₀ := abs_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  rw [continuous_def]; intro U hU; rw [isOpen_iff_forall_mem_open]; intro a₀ ha₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a₀.toMulti ha₀
  refine ⟨VagueMulti.toMulti ⁻¹' Metric.ball a₀.toMulti ε, Set.preimage_mono hball, ?_,
    Metric.mem_ball_self hε⟩
  rw [show VagueMulti.toMulti ⁻¹' Metric.ball a₀.toMulti ε =
      (fun a : VagueMulti V ↦ dist a.toMulti a₀.toMulti) ⁻¹' Set.Iio ε from
    Set.ext fun _ ↦ Metric.mem_ball]
  exact isOpen_Iio.preimage (hdist_cont a₀.toMulti)

/-- Coincidence of the `multiConfigDist` metric topology with `multiVagueTopology V`. -/
theorem topologicalSpace_multiConfig_eq_vague {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] (V : SpatialTestFamily X) :
    (inferInstance : TopologicalSpace (MultiConfig V)) = multiVagueTopology V := by
  refine le_antisymm ?_ ?_
  · rw [multiVagueTopology, ← continuous_iff_le_induced, continuous_pi_iff]
    exact fun g ↦ continuous_multiSum_compactlySupported V g
  · rw [TopologicalSpace.le_def]; intro U hU
    have hmk : Continuous[multiVagueTopology V, inferInstance] (VagueMulti.mk (V := V)) := by
      rw [continuous_induced_rng]; exact continuous_induced_dom
    exact @IsOpen.preimage (MultiConfig V) (VagueMulti V) (multiVagueTopology V) inferInstance
      VagueMulti.mk hmk (VagueMulti.toMulti ⁻¹' U)
      ((continuous_toMulti_vague_to_metric V).isOpen_preimage U hU)

/-! ### Convergence helpers, completeness, separability, and Polish structure -/

/-- If `K` is compact and contains no particles of `γ`, then any sequence converging to `γ` in
`MultiConfig V` eventually has zero particles in `K`. -/
theorem eventually_mult_eq_zero_on_compact {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [LocallyCompactSpace X] {V : SpatialTestFamily X} {γ : MultiConfig V} {K : Set X}
    (hK : IsCompact K) (h0 : ∀ y ∈ K, γ.mult y = 0) {β : ℕ → MultiConfig V}
    (hlim : Filter.Tendsto β Filter.atTop (𝓝 γ)) :
    ∀ᶠ m in Filter.atTop, ∀ y ∈ K, (β m).mult y = 0 := by
  let E : CompactExhaustion X := CompactExhaustion.choice X
  obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hK
  have hdisj : Disjoint ((interior (E (n + 1)))ᶜ ∪ (multiGround γ).pts) K := by
    rw [Set.disjoint_left]; rintro x (hx1 | hx2) hxK
    · exact hx1 (E.subset_interior_succ n (hn hxK))
    · exact hx2 (h0 x hxK)
  obtain ⟨f, hf0, hf1, hf_mem⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior.isClosed_compl.union (multiGround γ).isClosed_pts) hK.isClosed hdisj
  let g : C_c(X, ℝ) := ⟨f, IsCompact.of_isClosed_subset (E.isCompact (n + 1))
    (isClosed_tsupport _) (closure_minimal (fun x (hx : f x ≠ 0) ↦ by_contra fun hxE ↦
      hx (hf0 (Or.inl fun hx_int ↦ hxE (interior_subset hx_int)))) (E.isClosed (n + 1)))⟩
  have hγg : multiSum γ g = 0 := by
    have hzero : ∀ x : X, (γ.mult x : ℝ) * g x = 0 := fun x ↦ by
      by_cases hx : γ.mult x = 0
      · simp [hx]
      · have hfx : f x = 0 := hf0 (Or.inr hx)
        change (γ.mult x : ℝ) * f x = 0; simp [hfx]
    simp [multiSum_def, hzero]
  have htend : Filter.Tendsto (fun m ↦ multiSum (β m) g) Filter.atTop (𝓝 0) :=
    hγg ▸ ((continuous_multiSum_compactlySupported V g).tendsto γ).comp hlim
  filter_upwards [(Metric.tendsto_nhds.mp htend) (1 / 2) (by norm_num)] with m hm y hyK
  have hcard := multiCardOn_le_of_ge_on_compact (β m) hK g.hasCompactSupport
    (fun z ↦ (hf_mem z).1) zero_lt_one fun z hz ↦ (hf1 hz).ge
  have hsum_lt : multiSum (β m) g < 1 / 2 := by
    rw [Real.dist_eq, sub_zero] at hm; exact (le_abs_self _).trans_lt hm
  have hcard_lt : multiCardOn K hK (β m) < 1 := by
    exact_mod_cast (by linarith [div_one (multiSum (β m) g)] : (multiCardOn K hK (β m) : ℝ) < 1)
  by_contra hne
  have hle : (β m).mult y ≤ multiCardOn K hK (β m) := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    ((Set.Finite.mem_toFinset _).mpr ⟨hyK, hne⟩)
  omega

/-- If `Δ` is a compact isolating neighborhood of `x` (`Δ ∩ p(γ) ⊆ {x}` and `x ∈ interior Δ`),
then eventually `multiCardOn Δ hΔ (β m) = γ.mult x`. -/
theorem eventually_multiCardOn_eq_of_isolating {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [LocallyCompactSpace X] {V : SpatialTestFamily X} {γ : MultiConfig V} {x : X} {Δ : Set X}
    (hΔ : IsCompact Δ) (hx : x ∈ interior Δ) (hiso : ∀ y ∈ Δ, y ≠ x → γ.mult y = 0)
    {β : ℕ → MultiConfig V} (hlim : Filter.Tendsto β Filter.atTop (𝓝 γ)) :
    ∀ᶠ m in Filter.atTop, multiCardOn Δ hΔ (β m) = γ.mult x := by
  obtain ⟨K₁, hK₁, hx_int₁, hK₁_sub⟩ := exists_compact_subset isOpen_interior hx
  have hbd_cpt : IsCompact (Δ \ interior K₁) := hΔ.diff isOpen_interior
  have hbd_zero : ∀ y ∈ Δ \ interior K₁, γ.mult y = 0 := fun y ⟨hyΔ, hyK₁⟩ ↦
    hiso y hyΔ fun hyx ↦ hyK₁ (hyx ▸ hx_int₁)
  obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hK₁.isClosed
    (Set.disjoint_left.mpr fun _ hz1 hz2 ↦ hz1 (hK₁_sub hz2))
  let g : C_c(X, ℝ) := ⟨f, IsCompact.of_isClosed_subset hΔ (isClosed_tsupport _)
    (closure_minimal (fun z (hz : f z ≠ 0) ↦ by_contra fun hzΔ ↦
      hz (hf0 fun hz_int ↦ hzΔ (interior_subset hz_int))) hΔ.isClosed)⟩
  have hg_out : ∀ z ∉ Δ, g z = 0 := fun z hz ↦ hf0 fun hz_int ↦ hz (interior_subset hz_int)
  have hγg : multiSum γ g = (γ.mult x : ℝ) := by
    rw [multiSum_eq_sum_of_support_subset_compact γ hΔ hg_out]
    by_cases hmx : γ.mult x = 0
    · rw [hmx, Nat.cast_zero]; refine Finset.sum_eq_zero fun y hy ↦ ?_
      by_cases hyx : y = x
      · subst hyx; simp [hmx]
      · simp [hiso y ((Set.Finite.mem_toFinset _).mp hy).1 hyx]
    · have hx_mem : x ∈ (γ.locallyFinite hΔ).toFinset :=
        (Set.Finite.mem_toFinset _).mpr ⟨interior_subset hx, hmx⟩
      rw [Finset.sum_eq_single x (fun y hy hyx ↦ by
        simp [hiso y ((Set.Finite.mem_toFinset _).mp hy).1 hyx]) (fun hnx ↦ absurd hx_mem hnx)]
      have hfx : f x = 1 := hf1 (interior_subset hx_int₁)
      change (γ.mult x : ℝ) * f x = _; rw [hfx, mul_one]
  have htend : Filter.Tendsto (fun m ↦ multiSum (β m) g) Filter.atTop (𝓝 (γ.mult x : ℝ)) :=
    hγg ▸ ((continuous_multiSum_compactlySupported V g).tendsto γ).comp hlim
  filter_upwards [eventually_mult_eq_zero_on_compact hbd_cpt hbd_zero hlim,
    (Metric.tendsto_nhds.mp htend) (1 / 2) (by norm_num)] with m hm_bd hm_dist
  have hβg : multiSum (β m) g = (multiCardOn Δ hΔ (β m) : ℝ) := by
    rw [multiSum_eq_sum_of_support_subset_compact (β m) hΔ hg_out, multiCardOn_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rcases (Set.Finite.mem_toFinset _).mp hy with ⟨hyΔ, hym⟩
    have hyK₁ : y ∈ interior K₁ := by_contra fun hn ↦ hym (hm_bd y ⟨hyΔ, hn⟩)
    have hfy : f y = 1 := hf1 (interior_subset hyK₁)
    change ((β m).mult y : ℝ) * f y = _; rw [hfy, mul_one]
  rw [Real.dist_eq, hβg] at hm_dist
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : (multiCardOn Δ hΔ (β m) : ℝ) + 1 ≤ (γ.mult x : ℝ) := by exact_mod_cast hlt
    linarith [(abs_lt.mp hm_dist).1]
  · have : (γ.mult x : ℝ) + 1 ≤ (multiCardOn Δ hΔ (β m) : ℝ) := by exact_mod_cast hlt
    linarith [(abs_lt.mp hm_dist).2]

private lemma tendsto_atTop_of_injective {f : ℕ → ℕ} (hf : Function.Injective f) :
    Filter.Tendsto f Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro M
  let S : Finset ℕ := ((Set.finite_lt_nat M).preimage hf.injOn).toFinset
  refine ⟨S.sup id + 1, fun n hn ↦ not_lt.mp fun hlt ↦ ?_⟩
  exact Nat.not_succ_le_self (S.sup id)
    (hn.trans (Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr hlt)))

private lemma exists_seq_upper_bound {u : ℕ → ℝ} (hu : CauchySeq u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m, u m ≤ B := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL 1 zero_lt_one
  let B : ℝ := max 0 (max (|L| + 1)
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ u))
  refine ⟨B, le_max_left _ _, fun m ↦ le_trans ?_ (le_max_right _ _)⟩
  by_cases hm : N ≤ m
  · have h1 := hN m hm; rw [Real.dist_eq] at h1
    exact (by linarith [(abs_lt.mp h1).2, le_abs_self L] : u m ≤ |L| + 1).trans (le_max_left _ _)
  · exact (Finset.le_sup' (f := u) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

private lemma cauchySeq_multiSum_compactlySupported {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] (V : SpatialTestFamily X) {u : ℕ → MultiConfig V} (hu : CauchySeq u)
    (g : C_c(X, ℝ)) :
    CauchySeq fun m ↦ multiSum (u m) g := by
  have hnonneg : ∀ (h : C_c(X, ℝ)), (∀ x, 0 ≤ h x) → CauchySeq fun m ↦ multiSum (u m) h := by
    intro h hh
    obtain ⟨s₀, c₀, hc₀_pos, happrox⟩ := exists_approx_multiSum_nonneg V h hh
    have hcs_s : ∀ t : ℕ+, CauchySeq fun m ↦ multiSum (u m) (V t) := fun t ↦ by
      rw [Metric.cauchySeq_iff]; intro ε hε
      let r : ℝ := (2 : ℝ) ^ (-(t : ℕ) : ℤ) * (ε / (1 + ε))
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu r (by dsimp [r]; positivity)
      exact ⟨N, fun m hm l hl ↦ by
        rw [Real.dist_eq, ← multiConfigDistPart_def]
        exact multiConfigDistPart_lt_of_dist_lt V t hε (hN m hm l hl)⟩
    obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_seq_upper_bound (hcs_s s₀)
    let M : ℝ := B₀ / c₀ + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨s, c, hc_nn, herr⟩ := happrox hM_pos (ε := ε / 4) (by linarith)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hcs_s s) (ε / (2 * (c + 1))) (by positivity)
    refine ⟨N, fun m hm l hl ↦ ?_⟩
    have hm_le : multiSum (u m) (V s₀) ≤ c₀ * M := by
      dsimp [M]; nlinarith [hB₀ m, mul_div_cancel₀ B₀ hc₀_pos.ne']
    have hl_le : multiSum (u l) (V s₀) ≤ c₀ * M := by
      dsimp [M]; nlinarith [hB₀ l, mul_div_cancel₀ B₀ hc₀_pos.ne']
    have h1 := herr (u m) hm_le; have h2 := herr (u l) hl_le
    rw [abs_sub_comm (multiSum (u l) h)] at h2
    have hd := hN m hm l hl; rw [Real.dist_eq] at hd ⊢
    have hmid : |c * multiSum (u m) (V s) - c * multiSum (u l) (V s)| < ε / 2 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hc_nn]
      calc c * |multiSum (u m) (V s) - multiSum (u l) (V s)|
          ≤ (c + 1) * |multiSum (u m) (V s) - multiSum (u l) (V s)| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (c + 1) * (ε / (2 * (c + 1))) := mul_lt_mul_of_pos_left hd (by positivity)
        _ = ε / 2 := by field_simp
    linarith [abs_sub_le (multiSum (u m) h) (c * multiSum (u m) (V s)) (multiSum (u l) h),
      abs_sub_le (c * multiSum (u m) (V s)) (c * multiSum (u l) (V s)) (multiSum (u l) h)]
  obtain ⟨Lp, hLp⟩ := cauchySeq_tendsto_of_complete
    (hnonneg (ccPosPart g) fun _ ↦ le_max_right _ _)
  obtain ⟨Ln, hLn⟩ := cauchySeq_tendsto_of_complete
    (hnonneg (ccNegPart g) fun _ ↦ le_max_right _ _)
  exact Filter.Tendsto.cauchySeq
    ((hLp.sub hLn).congr fun m ↦ (multiSum_eq_pos_sub_neg (u m) g).symm)

private lemma sum_map_eq_sum_toFinset_count {X : Type*} [DecidableEq X] (μ : Multiset X)
    (g : X → ℝ) :
    (μ.map g).sum = ∑ x ∈ μ.toFinset, (μ.count x : ℝ) * g x := by
  conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq μ]
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  induction μ.toFinset.val using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, ih,
      Multiset.map_cons, Multiset.sum_cons]
    simp [Multiset.nsmul_singleton, nsmul_eq_mul]

/-- Finite subset of `ℕ+` whose complement has `2 ^ (-s)` tail sum strictly below `ε`. -/
theorem exists_finset_tail_two_zpow_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℕ+, (∑' s : {s : ℕ+ // s ∉ F}, (2 : ℝ) ^ (-(s.1 : ℕ) : ℤ)) < ε := by
  let e : ℕ ≃ ℕ+ := ⟨fun n ↦ ⟨n + 1, Nat.succ_pos _⟩, fun k ↦ (k : ℕ) - 1,
    fun n ↦ Nat.add_sub_cancel n 1, fun k ↦ PNat.coe_inj.mp (Nat.sub_add_cancel k.pos)⟩
  have hsum : HasSum ((fun k : ℕ+ ↦ (2 : ℝ) ^ (-(k : ℕ) : ℤ)) ∘ e) 1 :=
    e.hasSum_iff.mpr (tsum_two_zpow_neg_pnat ▸ summable_two_zpow_neg_pnat.hasSum)
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hsum.tendsto_sum_nat ε hε
  let F : Finset ℕ+ := (Finset.range S).map e.toEmbedding
  refine ⟨F, ?_⟩
  have hsplit := summable_two_zpow_neg_pnat.sum_add_tsum_compl (s := F)
  rw [tsum_two_zpow_neg_pnat] at hsplit
  change ∑ s ∈ F, (2 : ℝ) ^ (-(s : ℕ) : ℤ) +
    (∑' s : {s : ℕ+ // s ∉ F}, (2 : ℝ) ^ (-(s.1 : ℕ) : ℤ)) = 1 at hsplit
  have hF_eq : ∑ s ∈ F, (2 : ℝ) ^ (-(s : ℕ) : ℤ) =
      ∑ n ∈ Finset.range S, ((fun k : ℕ+ ↦ (2 : ℝ) ^ (-(k : ℕ) : ℤ)) ∘ e) n := by
    simp [F]
  have hdist := hS S le_rfl; rw [Real.dist_eq, ← hF_eq] at hdist
  linarith [(abs_lt.mp hdist).1]

private lemma multiConfigDist_tail_le {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X)
    (F : Finset ℕ+) (γ γ' : MultiConfig V) :
    (∑' s : {s : ℕ+ // s ∉ F}, (2 : ℝ) ^ (-(s.1 : ℕ) : ℤ) *
      (multiConfigDistPart V s.1 γ γ' / (1 + multiConfigDistPart V s.1 γ γ'))) ≤
      ∑' s : {s : ℕ+ // s ∉ F}, (2 : ℝ) ^ (-(s.1 : ℕ) : ℤ) :=
  Summable.tsum_le_tsum (fun s ↦ by
    have : 0 ≤ multiConfigDistPart V s.1 γ γ' := abs_nonneg _
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)))
    ((summable_multiConfigDist V γ γ').subtype _) (summable_two_zpow_neg_pnat.subtype _)

/-- `MultiConfig V` is a complete metric space when $X$ is a locally compact Polish space. -/
instance {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
    (V : SpatialTestFamily X) : CompleteSpace (MultiConfig V) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let E : CompactExhaustion X := CompactExhaustion.choice X
  have hex_μ : ∀ n : ℕ, ∃ μ : Multiset X, (∀ y ∈ μ, y ∈ E n) ∧
      ∀ g : C_c(X, ℝ), (∀ x ∉ E n, g x = 0) →
        Filter.Tendsto (fun m ↦ multiSum (u m) g) Filter.atTop (𝓝 ((μ.map g).sum)) := fun n ↦ by
    obtain ⟨s₀, c₀, hc₀_pos, hge₀⟩ := V.exists_ge_on_compact (E.isCompact n)
    obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_seq_upper_bound
      (cauchySeq_multiSum_compactlySupported V hu (V.toCompactlySupported s₀))
    let M_n : ℕ := Nat.floor (B₀ / c₀) + 1
    have hcard_lt : ∀ m, multiCardOn (E n) (E.isCompact n) (u m) < M_n := fun m ↦ by
      have hr : (multiCardOn (E n) (E.isCompact n) (u m) : ℝ) ≤ B₀ / c₀ :=
        (multiCardOn_le_of_ge_on_compact (u m) (E.isCompact n) (V.hasCompactSupport_seq s₀)
          (V.seq_nonneg s₀) hc₀_pos hge₀).trans
          ((div_le_div_iff_of_pos_right hc₀_pos).mpr (hB₀ m))
      exact_mod_cast lt_of_le_of_lt hr (Nat.lt_floor_add_one (B₀ / c₀))
    let cardFin : ℕ → Fin M_n := fun m ↦ ⟨multiCardOn (E n) (E.isCompact n) (u m), hcard_lt m⟩
    obtain ⟨c, hc_inf⟩ := Finite.exists_infinite_fiber cardFin
    have hs_inf : (cardFin ⁻¹' {c}).Infinite := Set.infinite_coe_iff.mp hc_inf
    let emb : ℕ ↪ ℕ :=
      (Set.Infinite.natEmbedding (cardFin ⁻¹' {c}) hs_inf).trans (Function.Embedding.subtype _)
    have hemb_card : ∀ k, (multiMultisetOn (E n) (E.isCompact n) (u (emb k))).card = c.1 :=
      fun k ↦ by
        rw [card_multiMultisetOn]
        exact congrArg Fin.val (Set.Infinite.natEmbedding (cardFin ⁻¹' {c}) hs_inf k).2
    have htuple : ∀ k, ∃ f : Fin c.1 → E n,
        Multiset.ofList (List.ofFn fun i ↦ (f i : X)) =
          multiMultisetOn (E n) (E.isCompact n) (u (emb k)) := fun k ↦ by
      have hmem_k : ∀ x ∈ multiMultisetOn (E n) (E.isCompact n) (u (emb k)), x ∈ E n :=
        fun _ hx ↦ mem_multiMultisetOn_imp hx
      have hcard_k := hemb_card k
      generalize multiMultisetOn (E n) (E.isCompact n) (u (emb k)) = ms at hmem_k hcard_k
      obtain ⟨l, rfl⟩ := Quotient.exists_rep ms
      have hlen : l.length = c.1 := by simpa using hcard_k
      refine ⟨fun i ↦ ⟨l.get (i.cast hlen.symm), hmem_k _ (List.get_mem l (i.cast hlen.symm))⟩, ?_⟩
      change Multiset.ofList (List.ofFn fun i : Fin c.1 ↦ l.get (i.cast hlen.symm)) =
        Multiset.ofList l
      congr 1; exact List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp
    let seqF : ℕ → (Fin c.1 → E n) := fun k ↦ (htuple k).choose
    have hK_cpt : CompactSpace (E n) := isCompact_iff_compactSpace.mp (E.isCompact n)
    obtain ⟨f_lim, _, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set (Fin c.1 → E n))).isSeqCompact
        fun k ↦ Set.mem_univ (seqF k)
    let μ : Multiset X := Multiset.ofList (List.ofFn fun i ↦ (f_lim i : X))
    refine ⟨μ, fun y hy ↦ ?_, fun g hg ↦ ?_⟩
    · rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hy) with ⟨i, rfl⟩; exact (f_lim i).2
    · obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_multiSum_compactlySupported V hu g)
      have hsub_tend : Filter.Tendsto (fun k ↦ multiSum (u (emb (ψ k))) g) Filter.atTop (𝓝 L) :=
        hL.comp ((tendsto_atTop_of_injective emb.injective).comp hψ_mono.tendsto_atTop)
      have htuple_lim : Filter.Tendsto (fun k ↦ multiSum (u (emb (ψ k))) g) Filter.atTop
          (𝓝 ((μ.map g).sum)) := by
        have hcongr : ∀ k, multiSum (u (emb (ψ k))) g =
            ∑ i : Fin c.1, g (seqF (ψ k) i : X) := fun k ↦ by
          rw [← sum_map_multiMultisetOn (E n) (E.isCompact n) (u (emb (ψ k))) hg,
            ← (htuple (ψ k)).choose_spec]
          simp [seqF, List.map_ofFn, List.sum_ofFn]
        have hμ_sum : (μ.map g).sum = ∑ i : Fin c.1, g (f_lim i : X) := by
          simp [μ, List.map_ofFn, List.sum_ofFn]
        simp_rw [hcongr, hμ_sum]
        have hsum_cont : Continuous fun f : Fin c.1 → E n ↦ ∑ i : Fin c.1, g (f i : X) :=
          _root_.continuous_finsetSum Finset.univ fun i _ ↦
            (g.continuous.comp continuous_subtype_val).comp (continuous_apply i)
        exact (hsum_cont.tendsto f_lim).comp hψ_lim
      rwa [tendsto_nhds_unique hsub_tend htuple_lim] at hL
  let μ : ℕ → Multiset X := fun n ↦ (hex_μ n).choose
  have hμ_tend : ∀ n (g : C_c(X, ℝ)), (∀ x ∉ E n, g x = 0) →
      Filter.Tendsto (fun m ↦ multiSum (u m) g) Filter.atTop (𝓝 (((μ n).map g).sum)) :=
    fun n ↦ (hex_μ n).choose_spec.2
  have hμ_compat : ∀ (x : X) {n m : ℕ}, E.find x + 1 ≤ n → n ≤ m →
      (μ n).count x = (μ m).count x := fun x {n m} hn hm ↦ by
    have hx_int : x ∈ interior (E n) :=
      interior_mono (E.subset hn) (E.subset_interior_succ (E.find x) (E.mem_find x))
    let F : Finset X := ((μ n).toFinset ∪ (μ m).toFinset).erase x
    have hx_disj : Disjoint ((F : Set X) ∪ (interior (E n))ᶜ) {x} := by
      rw [Set.disjoint_singleton_right]
      rintro (hxF | hxn)
      · exact (Finset.mem_erase.mp hxF).1 rfl
      · exact hxn hx_int
    obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed
      (F.finite_toSet.isClosed.union isOpen_interior.isClosed_compl) isClosed_singleton hx_disj
    let g : C_c(X, ℝ) := ⟨f, IsCompact.of_isClosed_subset (E.isCompact n) (isClosed_tsupport _)
      (closure_minimal (fun z (hz : f z ≠ 0) ↦ by_contra fun hzE ↦
        hz (hf0 (Or.inr fun hz_int ↦ hzE (interior_subset hz_int)))) (E.isClosed n))⟩
    have hg_En : ∀ z ∉ E n, g z = 0 := fun z hz ↦
      hf0 (Or.inr fun hz_int ↦ hz (interior_subset hz_int))
    have hg_Em : ∀ z ∉ E m, g z = 0 := fun z hz ↦ hg_En z fun hzn ↦ hz (E.subset hm hzn)
    have hmap_count : ∀ (c : Multiset X), (∀ y ∈ c, y ≠ x → y ∈ F) →
        (c.map g).sum = (c.count x : ℝ) := fun c hc ↦ by
      rw [sum_map_eq_sum_toFinset_count]
      by_cases hxc : x ∈ c.toFinset
      · rw [Finset.sum_eq_single x (fun y hy hyx ↦ ?_) (fun hnx ↦ absurd hxc hnx)]
        · have hfx : f x = 1 := hf1 rfl
          change (c.count x : ℝ) * f x = _; rw [hfx, mul_one]
        · have hfy : f y = 0 := hf0 (Or.inl (hc y (Multiset.mem_toFinset.mp hy) hyx))
          change (c.count y : ℝ) * f y = 0; simp [hfy]
      · rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hxc), Nat.cast_zero]
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hyx : y ≠ x := fun h ↦ hxc (h ▸ hy)
        have hfy : f y = 0 := hf0 (Or.inl (hc y (Multiset.mem_toFinset.mp hy) hyx))
        change (c.count y : ℝ) * f y = 0; simp [hfy]
    have hsum_n := hmap_count (μ n) fun y hy hyx ↦
      Finset.mem_erase.mpr ⟨hyx, Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hy)⟩
    have hsum_m := hmap_count (μ m) fun y hy hyx ↦
      Finset.mem_erase.mpr ⟨hyx, Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hy)⟩
    have heq := tendsto_nhds_unique (hμ_tend n g hg_En) (hμ_tend m g hg_Em)
    rw [hsum_n, hsum_m] at heq
    exact Nat.cast_injective heq
  let γ : MultiConfig V :=
    { mult := fun x ↦ (μ (E.find x + 1)).count x
      locallyFinite := fun K hK ↦ by
        obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hK
        refine (μ (n + 1)).toFinset.finite_toSet.subset fun x ⟨hxK, hne⟩ ↦ ?_
        have hfind : E.find x ≤ n := E.mem_iff_find_le.mp (hn hxK)
        have hcnt : (μ (E.find x + 1)).count x = (μ (n + 1)).count x :=
          hμ_compat x le_rfl (by omega)
        exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero (hcnt ▸ hne))) }
  have hpart_lim : ∀ s : ℕ+,
      Filter.Tendsto (fun m ↦ multiConfigDistPart V s (u m) γ) Filter.atTop (𝓝 0) := fun s ↦ by
    obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact (V.hasCompactSupport_seq s)
    have hVs_En : ∀ x ∉ E n, V s x = 0 := fun x hx ↦
      by_contra fun hne ↦ hx (hn (subset_tsupport (V s) hne))
    have hVs_En1 : ∀ x ∉ E (n + 1), V.toCompactlySupported s x = 0 := fun x hx ↦
      hVs_En x fun hxn ↦ hx (E.subset_succ n hxn)
    have hγ_eq : multiSum γ (V s) = ((μ (n + 1)).map (V.toCompactlySupported s)).sum := by
      rw [multiSum_eq_sum_of_support_subset_compact γ (E.isCompact n) hVs_En,
        sum_map_eq_sum_toFinset_count]
      simp only [SpatialTestFamily.toCompactlySupported_apply]
      let S : Finset X := (γ.locallyFinite (E.isCompact n)).toFinset ∪ (μ (n + 1)).toFinset
      have hL : ∑ x ∈ (γ.locallyFinite (E.isCompact n)).toFinset, (γ.mult x : ℝ) * V s x =
          ∑ x ∈ S, (γ.mult x : ℝ) * V s x := Finset.sum_subset Finset.subset_union_left fun x _ hx ↦
        by
          by_cases hxE : x ∈ E n
          · have hm0 : γ.mult x = 0 := by_contra fun hne ↦
              hx ((Set.Finite.mem_toFinset _).mpr ⟨hxE, hne⟩)
            simp [hm0]
          · simp [hVs_En x hxE]
      have hR : ∑ x ∈ (μ (n + 1)).toFinset, ((μ (n + 1)).count x : ℝ) * V s x =
          ∑ x ∈ S, ((μ (n + 1)).count x : ℝ) * V s x :=
        Finset.sum_subset Finset.subset_union_right fun x _ hx ↦ by
          rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hx)]; simp
      rw [hL, hR]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxE : x ∈ E n
      · have hfind : E.find x ≤ n := E.mem_iff_find_le.mp hxE
        have hcnt : γ.mult x = (μ (n + 1)).count x := hμ_compat x le_rfl (by omega)
        rw [hcnt]
      · simp [hVs_En x hxE]
    have ht : Filter.Tendsto (fun m ↦ multiSum (u m) (V s)) Filter.atTop (𝓝 (multiSum γ (V s))) :=
      hγ_eq.symm ▸ hμ_tend (n + 1) (V.toCompactlySupported s) hVs_En1
    have hsub := (ht.sub (tendsto_const_nhds (x := multiSum γ (V s)))).abs
    simpa [multiConfigDistPart_def] using hsub
  refine ⟨γ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨Fset, hF_tail⟩ := exists_finset_tail_two_zpow_lt (half_pos hε)
  have hfin_lim : Filter.Tendsto (fun m ↦ ∑ s ∈ Fset, (2 : ℝ) ^ (-(s : ℕ) : ℤ) *
      (multiConfigDistPart V s (u m) γ / (1 + multiConfigDistPart V s (u m) γ)))
      Filter.atTop (𝓝 0) := by
    have h_ind : ∀ G : Finset ℕ+, Filter.Tendsto (fun m ↦ ∑ s ∈ G, (2 : ℝ) ^ (-(s : ℕ) : ℤ) *
        (multiConfigDistPart V s (u m) γ / (1 + multiConfigDistPart V s (u m) γ)))
        Filter.atTop (𝓝 0) := fun G ↦ by
      induction G using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hp := hpart_lim a
        have ha_lim : Filter.Tendsto (fun m ↦ (2 : ℝ) ^ (-(a : ℕ) : ℤ) *
            (multiConfigDistPart V a (u m) γ / (1 + multiConfigDistPart V a (u m) γ)))
            Filter.atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul (hp.div (tendsto_const_nhds.add hp) (by norm_num))
        simpa using ha_lim.add ih
    exact h_ind Fset
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfin_lim (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [multiConfig_dist_def, multiConfigDist_def]
  let term : ℕ+ → ℝ := fun s ↦ (2 : ℝ) ^ (-(s : ℕ) : ℤ) *
    (multiConfigDistPart V s (u m) γ / (1 + multiConfigDistPart V s (u m) γ))
  have hterm_nn : ∀ s, 0 ≤ term s := fun s ↦ by
    have : 0 ≤ multiConfigDistPart V s (u m) γ := abs_nonneg _; dsimp [term]; positivity
  have hsplit := (summable_multiConfigDist V (u m) γ).sum_add_tsum_compl (s := Fset)
  change ∑ s ∈ Fset, term s + ∑' s : {s : ℕ+ // s ∉ Fset}, term s.1 = ∑' s, term s at hsplit
  rw [← hsplit]
  have h1 : ∑ s ∈ Fset, term s < ε / 2 := by
    have := hN m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Finset.sum_nonneg fun s _ ↦ hterm_nn s)] at this
    exact this
  linarith [multiConfigDist_tail_le V Fset (u m) γ]

/-- `MultiConfig V` is separable when $X$ is a locally compact Polish space. -/
instance {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
    (V : SpatialTestFamily X) : TopologicalSpace.SeparableSpace (MultiConfig V) := by
  classical
  by_cases hneX : Nonempty X
  · have : Nonempty X := hneX
    let d : ℕ → X := TopologicalSpace.denseSeq X
    have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq X
    let ofIndices : Multiset ℕ → MultiConfig V := fun s ↦
      { mult := fun x ↦ (s.map d).count x
        locallyFinite := fun _ _ ↦ (s.map d).toFinset.finite_toSet.subset fun x ⟨_, hx⟩ ↦
          Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hx)) }
    refine TopologicalSpace.SeparableSpace.of_denseRange ofIndices ?_
    rw [Metric.denseRange_iff]; intro γ ε hε
    obtain ⟨Fset, hF_tail⟩ := exists_finset_tail_two_zpow_lt (half_pos hε)
    let K : Set X := ⋃ s ∈ Fset, tsupport (V s)
    have hK : IsCompact K := Fset.finite_toSet.isCompact_biUnion fun s _ ↦ V.hasCompactSupport_seq s
    obtain ⟨l, hl⟩ := Quotient.exists_rep (multiMultisetOn K hK γ)
    have hl_ms : Multiset.ofList l = multiMultisetOn K hK γ := hl
    let δ : ℝ := ε / (2 * (l.length + 1))
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hex_idx : ∀ x : X, ∃ m : ℕ, ∀ s ∈ Fset, |V s (d m) - V s x| < δ := fun x ↦ by
      let U : Set X := ⋂ s ∈ Fset, (fun y ↦ |V s y - V s x|) ⁻¹' Set.Iio δ
      have hU_open : IsOpen U := isOpen_biInter_finset fun s _ ↦
        isOpen_Iio.preimage (((V.continuous_seq s).sub continuous_const).abs)
      have hxU : x ∈ U := Set.mem_iInter₂.mpr fun s _ ↦ by simp [hδ_pos]
      obtain ⟨m, hm⟩ := hd.exists_mem_open hU_open ⟨x, hxU⟩
      exact ⟨m, fun s hs ↦ Set.mem_iInter₂.mp hm s hs⟩
    let idxOf : X → ℕ := fun x ↦ (hex_idx x).choose
    let mset : Multiset ℕ := Multiset.ofList (l.map idxOf)
    refine ⟨mset, ?_⟩
    rw [dist_comm, multiConfig_dist_def, multiConfigDist_def]
    let term : ℕ+ → ℝ := fun s ↦ (2 : ℝ) ^ (-(s : ℕ) : ℤ) *
      (multiConfigDistPart V s (ofIndices mset) γ /
        (1 + multiConfigDistPart V s (ofIndices mset) γ))
    have hsplit := (summable_multiConfigDist V (ofIndices mset) γ).sum_add_tsum_compl (s := Fset)
    change ∑ s ∈ Fset, term s + ∑' s : {s : ℕ+ // s ∉ Fset}, term s.1 = ∑' s, term s at hsplit
    rw [← hsplit]
    have hsum_ofIndices : ∀ g : X → ℝ,
        multiSum (ofIndices mset) g = (l.map (fun x ↦ g (d (idxOf x)))).sum := fun g ↦ by
      let c : Multiset X := Multiset.ofList (l.map (fun x ↦ d (idxOf x)))
      have hc_eq : mset.map d = c := by simp [mset, c, Function.comp_def]
      rw [multiSum_def, tsum_eq_sum (s := c.toFinset) fun x hx ↦ by
        have h0 : (ofIndices mset).mult x = 0 := by
          dsimp [ofIndices]; rw [hc_eq]
          exact Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hx)
        simp [h0]]
      have h1 : ∑ x ∈ c.toFinset, ((ofIndices mset).mult x : ℝ) * g x = (c.map g).sum := by
        rw [sum_map_eq_sum_toFinset_count]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [ofIndices]; rw [hc_eq]
      rw [h1]; simp [c, Function.comp_def]
    have hpart_le : ∀ s ∈ Fset, multiConfigDistPart V s (ofIndices mset) γ < ε / 2 :=
      fun s hs ↦ by
        have hVsK : ∀ x ∉ K, V s x = 0 := fun x hx ↦
          by_contra fun hne ↦ hx (Set.mem_iUnion₂.mpr ⟨s, hs, subset_tsupport (V s) hne⟩)
        have hγ_s : multiSum γ (V s) = (l.map (V s)).sum := by
          rw [← sum_map_multiMultisetOn K hK γ hVsK, ← hl_ms]; simp
        rw [multiConfigDistPart_def, hsum_ofIndices (V s), hγ_s]
        have hlist_diff : ∀ L : List X,
            |(L.map (fun x ↦ V s (d (idxOf x)))).sum - (L.map (V s)).sum| ≤
              (L.length : ℝ) * δ := by
          intro L; induction L with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have ha := ((hex_idx a).choose_spec s hs).le
            calc |V s (d (idxOf a)) + (t.map (fun x ↦ V s (d (idxOf x)))).sum -
                    (V s a + (t.map (V s)).sum)|
                = |(V s (d (idxOf a)) - V s a) +
                    ((t.map (fun x ↦ V s (d (idxOf x)))).sum - (t.map (V s)).sum)| := by ring_nf
              _ ≤ |V s (d (idxOf a)) - V s a| +
                    |(t.map (fun x ↦ V s (d (idxOf x)))).sum - (t.map (V s)).sum| := abs_add_le _ _
              _ ≤ δ + (t.length : ℝ) * δ := add_le_add ha ih
              _ = ((t.length : ℝ) + 1) * δ := by ring
        calc |(l.map (fun x ↦ V s (d (idxOf x)))).sum - (l.map (V s)).sum|
            ≤ (l.length : ℝ) * δ := hlist_diff l
          _ < ((l.length : ℝ) + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ_pos
          _ = ε / 2 := by dsimp [δ]; field_simp
    have h1 : ∑ s ∈ Fset, term s ≤ (ε / 2) * ∑ s ∈ Fset, (2 : ℝ) ^ (-(s : ℕ) : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
      dsimp [term]
      have hd_nn : 0 ≤ multiConfigDistPart V s (ofIndices mset) γ := abs_nonneg _
      have hdiv : multiConfigDistPart V s (ofIndices mset) γ /
          (1 + multiConfigDistPart V s (ofIndices mset) γ) ≤ ε / 2 :=
        (div_le_self hd_nn (by linarith)).trans (hpart_le s hs).le
      exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (mul_comm _ _)
    have hsum_Fset_le : ∑ s ∈ Fset, (2 : ℝ) ^ (-(s : ℕ) : ℤ) ≤ 1 :=
      (summable_two_zpow_neg_pnat.sum_le_tsum Fset fun _ _ ↦ by positivity).trans_eq
        tsum_two_zpow_neg_pnat
    have h1' : ∑ s ∈ Fset, term s ≤ ε / 2 :=
      h1.trans (mul_le_of_le_one_right (by positivity) hsum_Fset_le)
    linarith [multiConfigDist_tail_le V Fset (ofIndices mset) γ]
  · have : IsEmpty X := not_nonempty_iff.mp hneX
    have : Subsingleton (MultiConfig V) := ⟨fun a b ↦ by ext x; exact IsEmpty.elim ‹_› x⟩
    infer_instance

/-- `MultiConfig V` is a Polish space when $X$ is a locally compact Polish space. -/
instance {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
    (V : SpatialTestFamily X) : PolishSpace (MultiConfig V) := inferInstance

/-- Borel measurable space on `MultiConfig V`. -/
instance {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
    (V : SpatialTestFamily X) : MeasurableSpace (MultiConfig V) := borel (MultiConfig V)

/-- `MultiConfig V` carries its Borel $\sigma$-algebra. -/
instance {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
    (V : SpatialTestFamily X) : BorelSpace (MultiConfig V) := ⟨rfl⟩

/-- The subset of simple configurations `{γ : MultiConfig V | ∀ x, γ.mult x ≤ 1}` is a $G_\delta$
subset of `MultiConfig V`, hence itself a Polish space via `IsGδ.polishSpace`. -/
theorem isGδ_simpleMultiConfigSet {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [LocallyCompactSpace X] (V : SpatialTestFamily X) :
    IsGδ {γ : MultiConfig V | ∀ x, γ.mult x ≤ 1} := by
  let E : CompactExhaustion X := CompactExhaustion.choice X
  have heq : {γ : MultiConfig V | ∀ x, γ.mult x ≤ 1} =
      ⋂ n : ℕ, {γ : MultiConfig V | ∀ x ∈ E n, γ.mult x ≤ 1} := by
    ext γ; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h _ x _ ↦ h x, fun h x ↦ h (E.find x) x (E.mem_find x)⟩
  rw [heq]; refine IsGδ.iInter fun n ↦ IsOpen.isGδ ?_
  rw [← isClosed_compl_iff]
  refine IsSeqClosed.isClosed fun β γ hβ hlim ↦ ?_
  have hex : ∀ m, ∃ x ∈ E n, 2 ≤ (β m).mult x := fun m ↦ by
    by_contra hall
    exact hβ m fun x hx ↦ not_lt.mp fun hgt ↦ hall ⟨x, hx, hgt⟩
  obtain ⟨x₀, hx₀E, φ, hφ_mono, hφ_lim⟩ :=
    (E.isCompact n).isSeqCompact fun m ↦ (hex m).choose_spec.1
  let S : Set X := (multiGround γ).pts \ {x₀}
  have hS_closed : IsClosed S := isClosed_of_locallyFinite fun K hK ↦
    ((multiGround γ).locallyFinite hK).subset fun _ ⟨⟨hy, _⟩, hyK⟩ ↦ ⟨hy, hyK⟩
  obtain ⟨Δ, hΔ, hx₀_int, hΔ_sub⟩ :=
    exists_compact_subset hS_closed.isOpen_compl (fun ⟨_, h⟩ ↦ h rfl)
  have hiso : ∀ y ∈ Δ, y ≠ x₀ → γ.mult y = 0 := fun y hyΔ hyx ↦
    by_contra fun hm ↦ hΔ_sub hyΔ ⟨hm, hyx⟩
  have hev_card := eventually_multiCardOn_eq_of_isolating hΔ hx₀_int hiso
    (hlim.comp hφ_mono.tendsto_atTop)
  have hev_in : ∀ᶠ k in Filter.atTop, (hex (φ k)).choose ∈ interior Δ :=
    hφ_lim.eventually (isOpen_interior.mem_nhds hx₀_int)
  obtain ⟨k, hk_card, hk_in⟩ := (hev_card.and hev_in).exists
  intro hγ_le
  have h2 : 2 ≤ (β (φ k)).mult (hex (φ k)).choose := (hex (φ k)).choose_spec.2
  have hle_card : (β (φ k)).mult (hex (φ k)).choose ≤ multiCardOn Δ hΔ (β (φ k)) :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      ((Set.Finite.mem_toFinset _).mpr ⟨interior_subset hk_in, by omega⟩)
  have hγ_x₀ := hγ_le x₀ hx₀E
  dsimp [Function.comp_def] at hk_card
  omega

end

end Papers.arxiv_2112_04992
