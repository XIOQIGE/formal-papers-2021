module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2107_08081.SymmetricPair
import Papers.arxiv_2107_08081.CommutingOperators
import Papers.arxiv_2107_08081.JacobianDiscriminant

/-!
# Maximal-Rank Pairs, Restricted Root Spaces, and Discriminants (§2.4, §2.5, §2.7, §2.10)

This file formalizes the general structural theory of Cartan subspaces, restricted root-space
decompositions, maximal-rank symmetric pairs, regular elements, automatic gradient tangency, and
the comparison between the symmetric-pair discriminant $D$ and the gradient-wedge discriminant
$\varphi$ in §2.4, §2.5, §2.7, and §2.10 of Mustapha Raïs, *Discriminants et sommes de carrés*
(`arXiv:2107.08081v1`). All proofs use only standard Lean axioms.

## Main declarations

* `SymmetricLiePair.IsAbelianSubspace`, `SymmetricLiePair.IsCartanSubspace`,
  `SymmetricLiePair.exists_isCartanSubspace_le`, `SymmetricLiePair.centralizerK`,
  `SymmetricLiePair.centralizerP`, `SymmetricLiePair.centralizerP_eq_self`: Cartan subspaces of `p`
  and centralizers in `k` and `p`.
* `SymmetricLiePair.rootSpace`, `SymmetricLiePair.roots`, `SymmetricLiePair.multiplicity`,
  `SymmetricLiePair.pRootSpace`, `SymmetricLiePair.kRootSpace`, `SymmetricLiePair.IsPositiveSystem`,
  `SymmetricLiePair.exists_positiveRoots`, `SymmetricLiePair.finrank_pRootSpace_eq_multiplicity`,
  `SymmetricLiePair.finrank_kRootSpace_eq_multiplicity`: restricted root spaces `g_λ`, `p_λ`, `k_λ`,
  positive root systems `Δ₊(𝔞)`, and equality of multiplicities `dim g_λ = dim p_λ = dim k_λ`.
* `SymmetricLiePair.iSup_kRootSpace_eq_top`, `SymmetricLiePair.iSup_pRootSpace_eq_top`,
  `SymmetricLiePair.iSup_rootSpace_eq_top`, `SymmetricLiePair.charpoly_ad_eq`,
  `SymmetricLiePair.charpoly_opF_eq`, `SymmetricLiePair.charpoly_opG_eq`: §2.5 orthogonal root-space
  decompositions and characteristic-polynomial formulas for `ad x`, `f(x)`, and `g(x)` (`x ∈ 𝔞`).
* `SymmetricLiePair.discriminant`, `SymmetricLiePair.discriminant_eq_prod_roots`,
  `SymmetricLiePair.IsRegular`, `SymmetricLiePair.isRegular_on_cartan_iff`,
  `SymmetricLiePair.dense_regularInCartan`: discriminant `D = P_{r - l}` of a symmetric pair, its
  product formula `∏_{λ ∈ Δ₊} λ(x)^{2 μ(λ)}` on `𝔞`, regular elements, and density of `𝔞_reg`.
* `SymmetricLiePair.normalizer_eq_rootSpace_zero`, `SymmetricLiePair.rootSpace_zero_eq_cartan_iff`,
  `SymmetricLiePair.centralizerK_eq_bot_iff_exists_injective_mapB`,
  `SymmetricLiePair.centralizerK_eq_bot_iff_exists_det_opG_ne_zero`,
  `SymmetricLiePair.discriminant_eq_det_opG_of_centralizerK_eq_bot`: §2.4 characterization of
  maximal-rank symmetric pairs and equality `D(x) = det g(x)`.
* `SymmetricLiePair.range_mapB_eq_orthogonal_of_regular`,
  `SymmetricLiePair.gradient_mem_cartan_of_mapB_orth`: §2.7 identification `[k, x] = 𝔞ᗮ` on `𝔞_reg`
  and automatic tangency `∇p(x) ∈ 𝔞` for invariant differentiable functions.
* `SymmetricLiePair.discriminant_eq_prod_sq_mul`,
  `SymmetricLiePair.discriminant_eq_zero_iff_prod_sq`,
  `SymmetricLiePair.discriminant_eq_prod_sq_of_multiplicity_one`: §2.10 comparison of
  `D(x) = ∏_{λ ∈ Δ₊} λ(x)^{2 μ(λ)}` and `φ(x) = ∏_{λ ∈ Δ₊} λ(x)²` on `𝔞`.
-/

public section

namespace Papers.arxiv_2107_08081

open Matrix Module Polynomial Set
open scoped InnerProductSpace RealInnerProductSpace

namespace SymmetricLiePair

variable {g : Type*} [TauCeti.NormedLieRing g] [LieAlgebra.InnerProductLieAlgebra ℝ g]
  [FiniteDimensional ℝ g]
variable (P : SymmetricLiePair g)

/-- `det f(x) = P_r(x)` on `p` (`r = dim p`). -/
theorem polyP_top_eq_det_opF (x : P.p) :
    P.polyP (Module.finrank ℝ P.p) x = LinearMap.det (P.opF x) := by
  rw [polyP_def, Nat.sub_self, linearMap_det_eq_sign_charpoly_coeff_zero]

/-- `det g(x) = Q_s(x)` on `p` (`s = dim k`). -/
theorem polyQ_top_eq_det_opG (x : P.p) :
    P.polyQ (Module.finrank ℝ P.kSub) x = LinearMap.det (P.opG x) := by
  rw [polyQ_def, Nat.sub_self, linearMap_det_eq_sign_charpoly_coeff_zero]

/-- Cardinality `C(dim p, k) * C(dim k, k)` of the minor index set in Raïs's Remark (§2). -/
theorem card_minor_index_polyP (k : ℕ) :
    Fintype.card (Set.powersetCard (Fin (Module.finrank ℝ P.p)) k ×
      Set.powersetCard (Fin (Module.finrank ℝ P.kSub)) k) =
      (Module.finrank ℝ P.p).choose k * (Module.finrank ℝ P.kSub).choose k := by
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, Set.powersetCard.card,
    ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin, Nat.card_fin]

/-- §2 Remark (lines 707–709): for `k > dim k` (with `k ≤ dim p`), `P_k(x) = 0` identically. -/
theorem polyP_eq_zero_of_gt_finrank_kSub {k : ℕ} (hk : k ≤ Module.finrank ℝ P.p)
    (hgt : Module.finrank ℝ P.kSub < k) (x : P.p) :
    P.polyP k x = 0 := by
  rw [P.polyP_eq_zero_iff_finrank_range_opF_lt hk, P.finrank_range_opF_eq_finrank_range_mapB]
  exact lt_of_le_of_lt (LinearMap.finrank_range_le (P.mapB x)) hgt

/-- `ker g(x) = ker B(x)` on `p`. -/
theorem ker_opG_eq_ker_mapB (x : P.p) :
    LinearMap.ker (P.opG x) = LinearMap.ker (P.mapB x) := by
  rw [P.opG_def, ← P.adjoint_mapB x, LinearMap.ker_adjoint_comp_self]

/-- An abelian subspace `𝔞 ⊆ p`: `[x, y] = 0` for all `x, y ∈ 𝔞` (§2.4). -/
@[expose] def IsAbelianSubspace (a : Submodule ℝ P.p) : Prop :=
  ∀ x ∈ a, ∀ y ∈ a, ⁅(x : g), (y : g)⁆ = 0

/-- A Cartan subspace `𝔞 ⊆ p`: a maximal abelian subspace of `p` (§2.4). -/
@[expose] def IsCartanSubspace (a : Submodule ℝ P.p) : Prop :=
  P.IsAbelianSubspace a ∧ ∀ b : Submodule ℝ P.p, P.IsAbelianSubspace b → a ≤ b → a = b

theorem IsCartanSubspace.isAbelian {a : Submodule ℝ P.p} (ha : P.IsCartanSubspace a) :
    P.IsAbelianSubspace a :=
  ha.1

/-- Every abelian subspace of `p` is contained in a Cartan subspace of `p`. -/
theorem exists_isCartanSubspace_le (a₀ : Submodule ℝ P.p) (ha₀ : P.IsAbelianSubspace a₀) :
    ∃ a : Submodule ℝ P.p, P.IsCartanSubspace a ∧ a₀ ≤ a := by
  classical
  suffices h : ∀ d : ℕ, ∀ b : Submodule ℝ P.p, P.IsAbelianSubspace b →
      Module.finrank ℝ P.p - Module.finrank ℝ b = d →
      ∃ a : Submodule ℝ P.p, P.IsCartanSubspace a ∧ b ≤ a from
    h _ a₀ ha₀ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro b hb hd
    by_cases hmax : ∀ c : Submodule ℝ P.p, P.IsAbelianSubspace c → b ≤ c → b = c
    · exact ⟨b, ⟨hb, hmax⟩, le_rfl⟩
    · push Not at hmax
      obtain ⟨c, hc, hbc, hne⟩ := hmax
      have hlt : Module.finrank ℝ b < Module.finrank ℝ c :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hbc hne)
      have hle_top : Module.finrank ℝ c ≤ Module.finrank ℝ P.p := Submodule.finrank_le c
      obtain ⟨a, ha, hca⟩ := ih (Module.finrank ℝ P.p - Module.finrank ℝ c) (by omega) c hc rfl
      exact ⟨a, ha, hbc.trans hca⟩

/-- The centralizer `𝔪 = {z ∈ k | ∀ x ∈ 𝔞, [x, z] = 0}` of `𝔞` in `k` (§2.5). -/
@[expose] def centralizerK (a : Submodule ℝ P.p) : Submodule ℝ P.kSub where
  carrier := {z : P.kSub | ∀ x : a, ⁅(x.1 : g), (z : g)⁆ = 0}
  zero_mem' x := by simp
  add_mem' {z₁ z₂} hz₁ hz₂ x := by
    change ⁅(x.1 : g), (z₁ : g) + (z₂ : g)⁆ = 0
    rw [lie_add, hz₁ x, hz₂ x, add_zero]
  smul_mem' c {z} hz x := by
    change ⁅(x.1 : g), c • (z : g)⁆ = 0
    rw [lie_smul, hz x, smul_zero]

/-- The centralizer `{y ∈ p | ∀ x ∈ 𝔞, [x, y] = 0}` of `𝔞` in `p`. -/
def centralizerP (a : Submodule ℝ P.p) : Submodule ℝ P.p where
  carrier := {y : P.p | ∀ x : a, ⁅(x.1 : g), (y : g)⁆ = 0}
  zero_mem' x := by simp
  add_mem' {y₁ y₂} hy₁ hy₂ x := by
    change ⁅(x.1 : g), (y₁ : g) + (y₂ : g)⁆ = 0
    rw [lie_add, hy₁ x, hy₂ x, add_zero]
  smul_mem' c {y} hy x := by
    change ⁅(x.1 : g), c • (y : g)⁆ = 0
    rw [lie_smul, hy x, smul_zero]

/-- Maximality: if `𝔞` is a Cartan subspace of `p`, then its centralizer in `p` equals `𝔞`. -/
theorem centralizerP_eq_self {a : Submodule ℝ P.p} (ha : P.IsCartanSubspace a) :
    P.centralizerP a = a := by
  refine le_antisymm (fun y hy ↦ ?_) (fun x hx z ↦ ha.1 z.1 z.2 x hx)
  have hab : P.IsAbelianSubspace (a ⊔ (ℝ ∙ y)) := by
    intro u hu v hv
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    have huy : ⁅(u₁ : g), (y : g)⁆ = 0 := hy ⟨u₁, hu₁⟩
    have hyv : ⁅(y : g), (v₁ : g)⁆ = 0 := by
      rw [← lie_skew, hy ⟨v₁, hv₁⟩, neg_zero]
    simp only [Submodule.coe_add, SetLike.val_smul, add_lie, lie_add, smul_lie, lie_smul,
      ha.1 u₁ hu₁ v₁ hv₁, huy, hyv, lie_self, smul_zero, add_zero]
  have heq := ha.2 (a ⊔ (ℝ ∙ y)) hab le_sup_left
  rw [heq]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)

/-- The linear family `x ↦ ad x` parameterized by `𝔞 ≤ p`. -/
noncomputable def adFamily (a : Submodule ℝ P.p) : a →ₗ[ℝ] (g →ₗ[ℝ] g) where
  toFun x := LieAlgebra.ad ℝ g (x.1 : g)
  map_add' x y := by ext ξ; simp
  map_smul' c x := by ext ξ; simp

theorem adFamily_isSymmetric (a : Submodule ℝ P.p) (x : a) :
    (P.adFamily a x).IsSymmetric :=
  P.ad_isSymmetric x.1

theorem adFamily_commute {a : Submodule ℝ P.p} (ha : P.IsAbelianSubspace a) (x y : a) :
    Commute (P.adFamily a x) (P.adFamily a y) := by
  rw [commute_iff_eq]
  ext ξ
  change ⁅(x.1 : g), ⁅(y.1 : g), ξ⁆⁆ = ⁅(y.1 : g), ⁅(x.1 : g), ξ⁆⁆
  have hjac := leibniz_lie (x.1 : g) (y.1 : g) ξ
  rw [ha x.1 x.2 y.1 y.2, zero_lie, zero_add] at hjac
  exact hjac

/-- The restricted root / weight space `g_λ = {ξ ∈ g | ∀ x ∈ 𝔞, [x, ξ] = λ(x) ξ}` (§2.5). -/
noncomputable def rootSpace (a : Submodule ℝ P.p) (lam : Module.Dual ℝ a) : Submodule ℝ g :=
  commutingWeightSpace (P.adFamily a) lam

@[grind =]
theorem mem_rootSpace_iff (a : Submodule ℝ P.p) (lam : Module.Dual ℝ a) {ξ : g} :
    ξ ∈ P.rootSpace a lam ↔ ∀ x : a, ⁅(x.1 : g), ξ⁆ = lam x • ξ := by
  rw [rootSpace, mem_commutingWeightSpace_iff]
  rfl

/-- Distinct restricted root spaces `g_λ` and `g_μ` (`λ ≠ μ`) are mutually orthogonal. -/
theorem inner_eq_zero_of_mem_rootSpace {a : Submodule ℝ P.p}
    {lam mu : Module.Dual ℝ a} (hne : lam ≠ mu)
    {u v : g} (hu : u ∈ P.rootSpace a lam) (hv : v ∈ P.rootSpace a mu) :
    ⟪u, v⟫_ℝ = 0 :=
  inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hne hu hv

/-- Multiplicity `μ(λ) = dim g_λ` of a linear form `λ` on `𝔞` (§2.5). -/
@[expose] noncomputable def multiplicity (a : Submodule ℝ P.p) (lam : Module.Dual ℝ a) : ℕ :=
  Module.finrank ℝ (P.rootSpace a lam)

/-- `θ` maps `g_λ` into `g_{-λ}`. -/
theorem theta_mem_rootSpace_neg (a : Submodule ℝ P.p) (lam : Module.Dual ℝ a)
    {ξ : g} (hξ : ξ ∈ P.rootSpace a lam) :
    P.theta ξ ∈ P.rootSpace a (-lam) := by
  rw [P.mem_rootSpace_iff] at hξ ⊢
  intro x
  have hx : (x.1 : g) = -P.theta (x.1 : g) := by rw [P.mem_p.mp x.1.2, neg_neg]
  calc ⁅(x.1 : g), P.theta ξ⁆ = ⁅-P.theta (x.1 : g), P.theta ξ⁆ := by rw [← hx]
    _ = -P.theta ⁅(x.1 : g), ξ⁆ := by rw [neg_lie, ← P.theta.map_lie]
    _ = (-lam) x • P.theta ξ := by rw [hξ x, map_smul, LinearMap.neg_apply, neg_smul]

/-- `θ` restricts to a linear isomorphism `g_λ ≃ₗ[ℝ] g_{-λ}`, so `μ(-λ) = μ(λ)`. -/
noncomputable def thetaRootEquiv (a : Submodule ℝ P.p) (lam : Module.Dual ℝ a) :
    P.rootSpace a lam ≃ₗ[ℝ] P.rootSpace a (-lam) where
  toFun ξ := ⟨P.theta ξ.1, P.theta_mem_rootSpace_neg a lam ξ.2⟩
  invFun η := ⟨P.theta η.1, by simpa using P.theta_mem_rootSpace_neg a (-lam) η.2⟩
  left_inv ξ := Subtype.ext (P.theta_involutive ξ.1)
  right_inv η := Subtype.ext (P.theta_involutive η.1)
  map_add' ξ₁ ξ₂ := Subtype.ext (map_add P.theta ξ₁.1 ξ₂.1)
  map_smul' c ξ := Subtype.ext (map_smul P.theta c ξ.1)

@[simp]
theorem multiplicity_neg (a : Submodule ℝ P.p) (lam : Module.Dual ℝ a) :
    P.multiplicity a (-lam) = P.multiplicity a lam :=
  (P.thetaRootEquiv a lam).symm.finrank_eq

/-- The finite set of restricted roots `Δ(𝔞) = {λ ≠ 0 | g_λ ≠ 0}` (§2.5). -/
noncomputable def roots (a : Submodule ℝ P.p) (ha : P.IsAbelianSubspace a) :
    Finset (Module.Dual ℝ a) := by
  classical
  exact (exists_finset_iSup_commutingWeightSpace_eq_top (P.adFamily a)
    (P.adFamily_isSymmetric a) (P.adFamily_commute ha)).choose.erase 0

theorem mem_roots_iff (a : Submodule ℝ P.p) (ha : P.IsAbelianSubspace a)
    (lam : Module.Dual ℝ a) :
    lam ∈ P.roots a ha ↔ lam ≠ 0 ∧ P.rootSpace a lam ≠ ⊥ := by
  classical
  dsimp only [roots]
  have hspec := (exists_finset_iSup_commutingWeightSpace_eq_top (P.adFamily a)
    (P.adFamily_isSymmetric a) (P.adFamily_commute ha)).choose_spec.1
  rw [Finset.mem_erase, hspec]
  rfl

theorem ne_zero_of_mem_roots {a : Submodule ℝ P.p} {ha : P.IsAbelianSubspace a}
    {lam : Module.Dual ℝ a} (hlam : lam ∈ P.roots a ha) : lam ≠ 0 :=
  ((P.mem_roots_iff a ha lam).mp hlam).1

theorem multiplicity_pos_of_mem_roots {a : Submodule ℝ P.p} {ha : P.IsAbelianSubspace a}
    {lam : Module.Dual ℝ a} (hlam : lam ∈ P.roots a ha) :
    0 < P.multiplicity a lam :=
  Nat.pos_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp ((P.mem_roots_iff a ha lam).mp hlam).2)

theorem neg_mem_roots_iff {a : Submodule ℝ P.p} {ha : P.IsAbelianSubspace a}
    {lam : Module.Dual ℝ a} :
    -lam ∈ P.roots a ha ↔ lam ∈ P.roots a ha := by
  have hiff (mu : Module.Dual ℝ a) : P.rootSpace a mu ≠ ⊥ ↔ 0 < P.multiplicity a mu :=
    ⟨fun h ↦ Nat.pos_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp h),
     fun h h0 ↦ by
      have : P.multiplicity a mu = 0 := Submodule.finrank_eq_zero.mpr h0
      omega⟩
  rw [P.mem_roots_iff, P.mem_roots_iff, neg_ne_zero, hiff, hiff, P.multiplicity_neg]

/-- Zero-weight space decomposition `g_0 = 𝔪 ⊕ centralizerP(𝔞)`. -/
theorem rootSpace_zero_eq_sup (a : Submodule ℝ P.p) :
    P.rootSpace a 0 =
      (P.centralizerK a).map P.kSub.subtype ⊔ (P.centralizerP a).map P.p.subtype := by
  refine le_antisymm (fun ξ hξ ↦ ?_) (sup_le ?_ ?_)
  · rw [P.mem_rootSpace_iff] at hξ
    have h1 : ∀ x : a, ⁅(x.1 : g), ξ⁆ = 0 := fun x ↦ by simpa using hξ x
    have h2 : ∀ x : a, ⁅(x.1 : g), P.theta ξ⁆ = 0 := fun x ↦ by
      have ht := congrArg P.theta (h1 x)
      rw [map_zero, P.theta.map_lie, P.mem_p.mp x.1.2, neg_lie, neg_eq_zero] at ht
      exact ht
    have hK : P.projK ξ ∈ P.centralizerK a := fun x ↦ by
      rw [P.coe_projK_apply, lie_smul, lie_add, h1 x, h2 x, add_zero, smul_zero]
    have hP : P.projP ξ ∈ P.centralizerP a := fun x ↦ by
      rw [P.coe_projP_apply, lie_smul, lie_sub, h1 x, h2 x, sub_zero, smul_zero]
    rw [← P.projK_add_projP ξ]
    exact Submodule.add_mem_sup ⟨P.projK ξ, hK, rfl⟩ ⟨P.projP ξ, hP, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [P.mem_rootSpace_iff]
    intro x
    simpa using hz x
  · rintro _ ⟨y, hy, rfl⟩
    rw [P.mem_rootSpace_iff]
    intro x
    simpa using hy x

theorem finrank_rootSpace_zero {a : Submodule ℝ P.p} (ha : P.IsCartanSubspace a) :
    Module.finrank ℝ (P.rootSpace a 0) =
      Module.finrank ℝ (P.centralizerK a) + Module.finrank ℝ a := by
  rw [P.rootSpace_zero_eq_sup a, P.centralizerP_eq_self ha]
  have horth : ∀ u ∈ (P.centralizerK a).map P.kSub.subtype,
      ∀ v ∈ a.map P.p.subtype, ⟪u, v⟫_ℝ = 0 := by
    rintro _ ⟨z, _, rfl⟩ _ ⟨y, _, rfl⟩
    exact P.inner_eq_zero_of_mem_k_mem_p z.2 y.2
  rw [← (orthogonalSupEquivProd _ _ horth).finrank_eq, Module.finrank_prod,
    ((P.centralizerK a).equivMapOfInjective P.kSub.subtype Subtype.val_injective).finrank_eq.symm,
    (a.equivMapOfInjective P.p.subtype Subtype.val_injective).finrank_eq.symm]

/-- §2.5 decomposition `g = g_0 ⊕ ⨁_{λ ∈ Δ(𝔞)} g_λ`. -/
theorem iSup_rootSpace_eq_top (a : Submodule ℝ P.p) (ha : P.IsAbelianSubspace a) :
    P.rootSpace a 0 ⊔ (⨆ lam ∈ P.roots a ha, P.rootSpace a lam) = ⊤ := by
  classical
  have hspec := (exists_finset_iSup_commutingWeightSpace_eq_top (P.adFamily a)
    (P.adFamily_isSymmetric a) (P.adFamily_commute ha)).choose_spec
  set S := (exists_finset_iSup_commutingWeightSpace_eq_top (P.adFamily a)
    (P.adFamily_isSymmetric a) (P.adFamily_commute ha)).choose
  rw [eq_top_iff, ← hspec.2]
  refine iSup₂_le fun lam hlam ↦ ?_
  by_cases h0 : lam = 0
  · subst h0; exact le_sup_left
  · exact le_trans (le_biSup (fun mu ↦ P.rootSpace a mu)
      (show lam ∈ S.erase 0 from Finset.mem_erase.mpr ⟨h0, hlam⟩)) le_sup_right

/-- Restricted space `p_λ = {y ∈ p | ∀ x ∈ 𝔞, f(x) y = λ(x)² y}` (§2.5). -/
@[expose] def pRootSpace (a : Submodule ℝ P.p) (lam : Module.Dual ℝ a) : Submodule ℝ P.p where
  carrier := {y : P.p | ∀ x : a, P.opF x.1 y = (lam x) ^ 2 • y}
  zero_mem' x := by simp
  add_mem' {y₁ y₂} hy₁ hy₂ x := by
    change P.opF x.1 (y₁ + y₂) = (lam x) ^ 2 • (y₁ + y₂)
    rw [map_add, hy₁ x, hy₂ x, smul_add]
  smul_mem' c {y} hy x := by
    change P.opF x.1 (c • y) = (lam x) ^ 2 • (c • y)
    rw [map_smul, hy x, smul_comm]

/-- Restricted space `k_λ = {z ∈ k | ∀ x ∈ 𝔞, g(x) z = λ(x)² z}` (§2.5). -/
def kRootSpace (a : Submodule ℝ P.p) (lam : Module.Dual ℝ a) : Submodule ℝ P.kSub where
  carrier := {z : P.kSub | ∀ x : a, P.opG x.1 z = (lam x) ^ 2 • z}
  zero_mem' x := by simp
  add_mem' {z₁ z₂} hz₁ hz₂ x := by
    change P.opG x.1 (z₁ + z₂) = (lam x) ^ 2 • (z₁ + z₂)
    rw [map_add, hz₁ x, hz₂ x, smul_add]
  smul_mem' c {z} hz x := by
    change P.opG x.1 (c • z) = (lam x) ^ 2 • (c • z)
    rw [map_smul, hz x, smul_comm]

@[simp]
theorem pRootSpace_neg (a : Submodule ℝ P.p) (lam : Module.Dual ℝ a) :
    P.pRootSpace a (-lam) = P.pRootSpace a lam := by
  ext y; simp [pRootSpace]

@[simp]
theorem kRootSpace_neg (a : Submodule ℝ P.p) (lam : Module.Dual ℝ a) :
    P.kRootSpace a (-lam) = P.kRootSpace a lam := by
  ext z; simp [kRootSpace]

/-- Every `ξ ∈ g_λ` projects to `projP ξ ∈ p_λ` and `projK ξ ∈ k_λ`. -/
theorem projP_and_projK_mem_of_mem_rootSpace (a : Submodule ℝ P.p) (lam : Module.Dual ℝ a)
    {ξ : g} (hξ : ξ ∈ P.rootSpace a lam) :
    P.projP ξ ∈ P.pRootSpace a lam ∧ P.projK ξ ∈ P.kRootSpace a lam := by
  rw [P.mem_rootSpace_iff] at hξ
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (P.opF_and_opG_of_ad_eigenvector x.1 (P.projK ξ) (P.projP ξ) (lam x)
      (by rw [P.projK_add_projP]; exact hξ x)).1
  · exact (P.opF_and_opG_of_ad_eigenvector x.1 (P.projK ξ) (P.projP ξ) (lam x)
      (by rw [P.projK_add_projP]; exact hξ x)).2

/-- Any element `η : g` satisfying `∀ x : a, [x, [x, η]] = (lam x)² • η` lies in `g_λ ⊔ g_{-λ}`. -/
theorem mem_rootSpace_sup_neg_of_ad_sq {a : Submodule ℝ P.p} (ha : P.IsAbelianSubspace a)
    (lam : Module.Dual ℝ a) {η : g}
    (hη : ∀ x : a, ⁅(x.1 : g), ⁅(x.1 : g), η⁆⁆ = (lam x) ^ 2 • η) :
    η ∈ P.rootSpace a lam ⊔ P.rootSpace a (-lam) := by
  classical
  obtain ⟨S, _, hS_top⟩ := exists_finset_iSup_commutingWeightSpace_eq_top (P.adFamily a)
    (P.adFamily_isSymmetric a) (P.adFamily_commute ha)
  let U := P.rootSpace a lam ⊔ P.rootSpace a (-lam)
  let T := S.filter fun mu ↦ mu ≠ lam ∧ mu ≠ -lam
  let V := ⨆ mu ∈ T, P.rootSpace a mu
  have hsup : U ⊔ V = ⊤ := by
    rw [eq_top_iff, ← hS_top]
    refine iSup₂_le fun mu hmu ↦ ?_
    by_cases hpm : mu = lam ∨ mu = -lam
    · rcases hpm with rfl | rfl
      · exact le_trans le_sup_left le_sup_left
      · exact le_trans le_sup_right le_sup_left
    · push Not at hpm
      exact le_trans (le_biSup (fun nu ↦ P.rootSpace a nu)
        (Finset.mem_filter.mpr ⟨hmu, hpm⟩)) le_sup_right
  have horth_UV : ∀ u ∈ U, ∀ v ∈ V, ⟪u, v⟫_ℝ = 0 := by
    intro u hu
    have hle : V ≤ (ℝ ∙ u)ᗮ := by
      refine iSup₂_le fun mu hmu w hw ↦ ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      obtain ⟨_, hne1, hne2⟩ := Finset.mem_filter.mp hmu
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
      rw [inner_add_left,
        inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hne1.symm hu₁ hw,
        inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hne2.symm hu₂ hw,
        add_zero]
    intro v hv
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hv)
  refine mem_of_sup_eq_top_of_orthogonal U V hsup horth_UV ?_
  have hle_η : V ≤ (ℝ ∙ η)ᗮ := by
    refine iSup₂_le fun mu hmu w hw ↦ ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    obtain ⟨_, hne1, hne2⟩ := Finset.mem_filter.mp hmu
    have hnot_sq : ¬ ∀ x : a, (mu x) ^ 2 = (lam x) ^ 2 :=
      fun hsq ↦ (dual_eq_or_eq_neg_of_sq_eq lam mu hsq).elim hne1 hne2
    push Not at hnot_sq
    obtain ⟨x, hx⟩ := hnot_sq
    have h1 : (lam x) ^ 2 * ⟪η, w⟫_ℝ = (mu x) ^ 2 * ⟪η, w⟫_ℝ := by
      have hw' := (P.mem_rootSpace_iff a mu).mp hw
      calc (lam x) ^ 2 * ⟪η, w⟫_ℝ = ⟪(lam x) ^ 2 • η, w⟫_ℝ := (real_inner_smul_left _ _ _).symm
        _ = ⟪⁅(x.1 : g), ⁅(x.1 : g), η⁆⁆, w⟫_ℝ := by rw [hη x]
        _ = ⟪⁅(x.1 : g), η⁆, ⁅(x.1 : g), w⁆⟫_ℝ :=
            P.inner_bracket_selfAdjoint (x.1 : g) _ w (P.mem_p.mp x.1.2)
        _ = ⟪η, ⁅(x.1 : g), ⁅(x.1 : g), w⁆⁆⟫_ℝ :=
            P.inner_bracket_selfAdjoint (x.1 : g) η _ (P.mem_p.mp x.1.2)
        _ = ⟪η, (mu x) ^ 2 • w⟫_ℝ := by rw [hw' x, lie_smul, hw' x, smul_smul, sq]
        _ = (mu x) ^ 2 * ⟪η, w⟫_ℝ := real_inner_smul_right _ _ _
    exact (mul_eq_zero.mp (show ((lam x) ^ 2 - (mu x) ^ 2) * ⟪η, w⟫_ℝ = 0 by
      linarith)).resolve_left (sub_ne_zero.mpr hx.symm)
  intro v hv
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle_η hv)

/-- §2.5 identity `g_λ + g_{-λ} = p_λ + k_λ`. -/
theorem rootSpace_sup_neg_eq_pRootSpace_sup_kRootSpace {a : Submodule ℝ P.p}
    (ha : P.IsAbelianSubspace a) (lam : Module.Dual ℝ a) :
    P.rootSpace a lam ⊔ P.rootSpace a (-lam) =
      (P.pRootSpace a lam).map P.p.subtype ⊔ (P.kRootSpace a lam).map P.kSub.subtype := by
  refine le_antisymm (sup_le ?_ ?_) (sup_le ?_ ?_)
  · intro ξ hξ
    obtain ⟨hp, hk⟩ := P.projP_and_projK_mem_of_mem_rootSpace a lam hξ
    rw [← P.projK_add_projP ξ, add_comm]
    exact Submodule.add_mem_sup ⟨P.projP ξ, hp, rfl⟩ ⟨P.projK ξ, hk, rfl⟩
  · intro ξ hξ
    obtain ⟨hp, hk⟩ := P.projP_and_projK_mem_of_mem_rootSpace a (-lam) hξ
    rw [P.pRootSpace_neg] at hp
    rw [P.kRootSpace_neg] at hk
    rw [← P.projK_add_projP ξ, add_comm]
    exact Submodule.add_mem_sup ⟨P.projP ξ, hp, rfl⟩ ⟨P.projK ξ, hk, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact P.mem_rootSpace_sup_neg_of_ad_sq ha lam fun x ↦ by
      simpa [coe_opF_apply] using congrArg Subtype.val (hy x)
  · rintro _ ⟨z, hz, rfl⟩
    exact P.mem_rootSpace_sup_neg_of_ad_sq ha lam fun x ↦ by
      simpa [coe_opG_apply] using congrArg Subtype.val (hz x)

/-- §2.5 multiplicity equality: for `λ ≠ 0`, `dim p_λ = μ(λ)` and `dim k_λ = μ(λ)`. -/
theorem finrank_pRootSpace_and_kRootSpace_eq_multiplicity {a : Submodule ℝ P.p}
    (ha : P.IsAbelianSubspace a) {lam : Module.Dual ℝ a} (hlam : lam ≠ 0) :
    Module.finrank ℝ (P.pRootSpace a lam) = P.multiplicity a lam ∧
      Module.finrank ℝ (P.kRootSpace a lam) = P.multiplicity a lam := by
  have hne_neg : lam ≠ -lam := fun heq ↦ hlam <| LinearMap.ext fun x ↦ by
    have hx := LinearMap.congr_fun heq x
    simp only [LinearMap.neg_apply, LinearMap.zero_apply] at hx ⊢
    linarith
  have horth_g : ∀ u ∈ P.rootSpace a lam, ∀ v ∈ P.rootSpace a (-lam), ⟪u, v⟫_ℝ = 0 :=
    fun u hu v hv ↦ inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a)
      hne_neg hu hv
  have horth_pk : ∀ u ∈ (P.pRootSpace a lam).map P.p.subtype,
      ∀ v ∈ (P.kRootSpace a lam).map P.kSub.subtype, ⟪u, v⟫_ℝ = 0 := by
    rintro _ ⟨y, _, rfl⟩ _ ⟨z, _, rfl⟩
    rw [real_inner_comm]
    exact P.inner_eq_zero_of_mem_k_mem_p z.2 y.2
  have hsum : Module.finrank ℝ (P.pRootSpace a lam) + Module.finrank ℝ (P.kRootSpace a lam) =
      2 * P.multiplicity a lam := by
    have h1 := congrArg (fun S : Submodule ℝ g ↦ Module.finrank ℝ S)
      (P.rootSpace_sup_neg_eq_pRootSpace_sup_kRootSpace ha lam)
    rw [← (orthogonalSupEquivProd _ _ horth_g).finrank_eq,
      ← (orthogonalSupEquivProd _ _ horth_pk).finrank_eq, Module.finrank_prod, Module.finrank_prod,
      ((P.pRootSpace a lam).equivMapOfInjective P.p.subtype Subtype.val_injective).finrank_eq.symm,
      ((P.kRootSpace a lam).equivMapOfInjective P.kSub.subtype
        Subtype.val_injective).finrank_eq.symm] at h1
    change P.multiplicity a lam + P.multiplicity a (-lam) = _ at h1
    rw [P.multiplicity_neg] at h1
    omega
  have hex : ∃ x₀ : a, lam x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hlam (LinearMap.ext hall)
  obtain ⟨x₀, hx₀⟩ := hex
  let toP : P.rootSpace a lam →ₗ[ℝ] P.pRootSpace a lam :=
    { toFun := fun ξ ↦ ⟨P.projP ξ.1, (P.projP_and_projK_mem_of_mem_rootSpace a lam ξ.2).1⟩
      map_add' := fun ξ₁ ξ₂ ↦ Subtype.ext (map_add P.projP ξ₁.1 ξ₂.1)
      map_smul' := fun c ξ ↦ Subtype.ext (map_smul P.projP c ξ.1) }
  let toK : P.rootSpace a lam →ₗ[ℝ] P.kRootSpace a lam :=
    { toFun := fun ξ ↦ ⟨P.projK ξ.1, (P.projP_and_projK_mem_of_mem_rootSpace a lam ξ.2).2⟩
      map_add' := fun ξ₁ ξ₂ ↦ Subtype.ext (map_add P.projK ξ₁.1 ξ₂.1)
      map_smul' := fun c ξ ↦ Subtype.ext (map_smul P.projK c ξ.1) }
  have hinjP : Function.Injective toP := by
    rw [injective_iff_map_eq_zero]
    intro ξ h0
    have hξ2 := (P.mem_rootSpace_iff a lam).mp ξ.2
    have hP0 : (P.projP ξ.1 : g) = 0 := congrArg (fun v : P.pRootSpace a lam ↦ (v.1 : g)) h0
    have hξK : ξ.1 ∈ P.kSub := by rw [← P.projK_add_projP ξ.1, hP0, add_zero]; exact (P.projK ξ.1).2
    have hbr_p : ⁅(x₀.1 : g), ξ.1⁆ ∈ P.p := P.bracket_mem_p_of_mem_p_mem_k x₀.1.2 hξK
    have hbr_k : ⁅(x₀.1 : g), ξ.1⁆ ∈ P.kSub := by rw [hξ2 x₀]; exact P.kSub.smul_mem _ hξK
    have hbr0 : ⁅(x₀.1 : g), ξ.1⁆ = 0 :=
      Submodule.disjoint_def.mp P.isCompl_kSub_p.disjoint _ hbr_k hbr_p
    rw [hξ2 x₀] at hbr0
    exact Subtype.ext ((smul_eq_zero.mp hbr0).resolve_left hx₀)
  have hinjK : Function.Injective toK := by
    rw [injective_iff_map_eq_zero]
    intro ξ h0
    have hξ2 := (P.mem_rootSpace_iff a lam).mp ξ.2
    have hK0 : (P.projK ξ.1 : g) = 0 := congrArg (fun v : P.kRootSpace a lam ↦ (v.1 : g)) h0
    have hξP : ξ.1 ∈ P.p := by rw [← P.projK_add_projP ξ.1, hK0, zero_add]; exact (P.projP ξ.1).2
    have hbr_k : ⁅(x₀.1 : g), ξ.1⁆ ∈ P.kSub := P.bracket_mem_k_of_mem_p x₀.1.2 hξP
    have hbr_p : ⁅(x₀.1 : g), ξ.1⁆ ∈ P.p := by rw [hξ2 x₀]; exact P.p.smul_mem _ hξP
    have hbr0 : ⁅(x₀.1 : g), ξ.1⁆ = 0 :=
      Submodule.disjoint_def.mp P.isCompl_kSub_p.disjoint _ hbr_k hbr_p
    rw [hξ2 x₀] at hbr0
    exact Subtype.ext ((smul_eq_zero.mp hbr0).resolve_left hx₀)
  have hleP : P.multiplicity a lam ≤ Module.finrank ℝ (P.pRootSpace a lam) :=
    LinearMap.finrank_le_finrank_of_injective hinjP
  have hleK : P.multiplicity a lam ≤ Module.finrank ℝ (P.kRootSpace a lam) :=
    LinearMap.finrank_le_finrank_of_injective hinjK
  omega

theorem finrank_pRootSpace_eq_multiplicity {a : Submodule ℝ P.p}
    (ha : P.IsAbelianSubspace a) {lam : Module.Dual ℝ a} (hlam : lam ≠ 0) :
    Module.finrank ℝ (P.pRootSpace a lam) = P.multiplicity a lam :=
  (P.finrank_pRootSpace_and_kRootSpace_eq_multiplicity ha hlam).1

theorem finrank_kRootSpace_eq_multiplicity {a : Submodule ℝ P.p}
    (ha : P.IsAbelianSubspace a) {lam : Module.Dual ℝ a} (hlam : lam ≠ 0) :
    Module.finrank ℝ (P.kRootSpace a lam) = P.multiplicity a lam :=
  (P.finrank_pRootSpace_and_kRootSpace_eq_multiplicity ha hlam).2

/-- A positive root system `Δ₊(𝔞) ⊆ Δ(𝔞)`: for every root `λ`, exactly one of `λ` and `-λ` lies
in `Δ₊(𝔞)` (§2.5). -/
@[expose] def IsPositiveSystem (a : Submodule ℝ P.p) (ha : P.IsAbelianSubspace a)
    (DeltaPos : Finset (Module.Dual ℝ a)) : Prop :=
  DeltaPos ⊆ P.roots a ha ∧
    (∀ lam ∈ DeltaPos, -lam ∉ DeltaPos) ∧
    ∀ lam ∈ P.roots a ha, lam ∈ DeltaPos ∨ -lam ∈ DeltaPos

/-- Every abelian subspace `𝔞 ⊆ p` admits a positive root system `Δ₊(𝔞)`. -/
theorem exists_positiveRoots (a : Submodule ℝ P.p) (ha : P.IsAbelianSubspace a) :
    ∃ DeltaPos : Finset (Module.Dual ℝ a), P.IsPositiveSystem a ha DeltaPos := by
  classical
  let l := Module.finrank ℝ a
  let b : Basis (Fin l) ℝ a := Module.finBasis ℝ a
  let lexPos : Module.Dual ℝ a → Prop := fun lam ↦
    ∃ i : Fin l, 0 < lam (b i) ∧ ∀ j : Fin l, j < i → lam (b j) = 0
  have hnot_both : ∀ lam : Module.Dual ℝ a, ¬ (lexPos lam ∧ lexPos (-lam)) := by
    rintro lam ⟨⟨i₁, hpos₁, hzero₁⟩, ⟨i₂, hpos₂, hzero₂⟩⟩
    simp only [LinearMap.neg_apply, Left.neg_pos_iff] at hpos₂
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := hzero₂ i₁ hlt
      simp only [LinearMap.neg_apply, neg_eq_zero] at this
      linarith
    · linarith
    · have := hzero₁ i₂ hgt
      linarith
  have heither : ∀ lam : Module.Dual ℝ a, lam ≠ 0 → lexPos lam ∨ lexPos (-lam) := by
    intro lam hlam
    have hne : (Finset.univ.filter fun i : Fin l ↦ lam (b i) ≠ 0).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
      apply hlam
      apply b.ext
      intro i
      simpa using hempty (Finset.mem_univ i)
    let S := Finset.univ.filter fun i : Fin l ↦ lam (b i) ≠ 0
    let i₀ := S.min' hne
    have hi₀_ne : lam (b i₀) ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hne)).2
    have hlt_zero : ∀ j : Fin l, j < i₀ → lam (b j) = 0 := by
      intro j hj
      by_contra hj_ne
      exact not_le_of_gt hj (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
    rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
    · right
      exact ⟨i₀, by simp [hneg], fun j hj ↦ by simp [hlt_zero j hj]⟩
    · left
      exact ⟨i₀, hpos, hlt_zero⟩
  refine ⟨(P.roots a ha).filter lexPos, Finset.filter_subset _ _, ?_, ?_⟩
  · intro lam hlam hneg
    exact hnot_both lam ⟨(Finset.mem_filter.mp hlam).2, (Finset.mem_filter.mp hneg).2⟩
  · intro lam hlam
    rcases heither lam (P.ne_zero_of_mem_roots hlam) with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hlam, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨P.neg_mem_roots_iff.mpr hlam, h2⟩)

/-- Pairwise orthogonality of `(pRootSpace a lam)_{lam ∈ DeltaPos}` and `centralizerP a`. -/
theorem pairwise_orthogonal_pRootSpace {a : Submodule ℝ P.p} {ha : P.IsAbelianSubspace a}
    {DeltaPos : Finset (Module.Dual ℝ a)} (hpos : P.IsPositiveSystem a ha DeltaPos) :
    let W : Option ↥DeltaPos → Submodule ℝ P.p :=
      fun | none => P.centralizerP a | some lam => P.pRootSpace a lam.1
    ((Finset.univ : Finset (Option ↥DeltaPos)) :
      Set (Option ↥DeltaPos)).Pairwise
      fun i j ↦ ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℝ = 0 := by
  intro W i _ j _ hij u hu v hv
  have hmem_g : ∀ (lam : Module.Dual ℝ a) (y : P.p), y ∈ P.pRootSpace a lam →
      (y : g) ∈ P.rootSpace a lam ⊔ P.rootSpace a (-lam) := fun lam y hy ↦ by
    rw [P.rootSpace_sup_neg_eq_pRootSpace_sup_kRootSpace ha lam]
    exact Submodule.mem_sup_left ⟨y, hy, rfl⟩
  have hmem_0 : ∀ y : P.p, y ∈ P.centralizerP a → (y : g) ∈ P.rootSpace a 0 := fun y hy ↦ by
    rw [P.rootSpace_zero_eq_sup a]
    exact Submodule.mem_sup_right ⟨y, hy, rfl⟩
  rcases i with _ | ⟨lam, hlam⟩ <;> rcases j with _ | ⟨mu, hmu⟩
  · exact absurd rfl hij
  · have hmu0 : mu ≠ 0 := P.ne_zero_of_mem_roots (hpos.1 hmu)
    obtain ⟨v₁, hv₁, v₂, hv₂, hveq⟩ := Submodule.mem_sup.mp (hmem_g mu v hv)
    change ⟪(u : g), (v : g)⟫_ℝ = 0
    rw [← hveq, inner_add_right,
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hmu0.symm
        (hmem_0 u hu) hv₁,
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a)
        (neg_ne_zero.mpr hmu0).symm (hmem_0 u hu) hv₂, add_zero]
  · have hlam0 : lam ≠ 0 := P.ne_zero_of_mem_roots (hpos.1 hlam)
    obtain ⟨u₁, hu₁, u₂, hu₂, hueq⟩ := Submodule.mem_sup.mp (hmem_g lam u hu)
    change ⟪(u : g), (v : g)⟫_ℝ = 0
    rw [← hueq, inner_add_left,
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hlam0
        hu₁ (hmem_0 v hv),
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a)
        (neg_ne_zero.mpr hlam0) hu₂ (hmem_0 v hv), add_zero]
  · have hne1 : lam ≠ mu := fun h ↦ hij (congrArg some (Subtype.ext h))
    have hne2 : lam ≠ -mu := fun h ↦ hpos.2.1 mu hmu (h ▸ hlam)
    have hne3 : -lam ≠ mu := fun h ↦ hpos.2.1 lam hlam (h ▸ hmu)
    have hne4 : -lam ≠ -mu := fun h ↦ hne1 (neg_inj.mp h)
    obtain ⟨u₁, hu₁, u₂, hu₂, hueq⟩ := Submodule.mem_sup.mp (hmem_g lam u hu)
    obtain ⟨v₁, hv₁, v₂, hv₂, hveq⟩ := Submodule.mem_sup.mp (hmem_g mu v hv)
    change ⟪(u : g), (v : g)⟫_ℝ = 0
    rw [← hueq, ← hveq, inner_add_left, inner_add_right, inner_add_right,
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hne1 hu₁ hv₁,
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hne2 hu₁ hv₂,
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hne3 hu₂ hv₁,
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hne4 hu₂ hv₂]
    ring

/-- Pairwise orthogonality of `(kRootSpace a lam)_{lam ∈ DeltaPos}` and `centralizerK a`. -/
theorem pairwise_orthogonal_kRootSpace {a : Submodule ℝ P.p} {ha : P.IsAbelianSubspace a}
    {DeltaPos : Finset (Module.Dual ℝ a)} (hpos : P.IsPositiveSystem a ha DeltaPos) :
    let W : Option ↥DeltaPos → Submodule ℝ P.kSub :=
      fun | none => P.centralizerK a | some lam => P.kRootSpace a lam.1
    ((Finset.univ : Finset (Option ↥DeltaPos)) :
      Set (Option ↥DeltaPos)).Pairwise
      fun i j ↦ ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℝ = 0 := by
  intro W i _ j _ hij u hu v hv
  have hmem_g : ∀ (lam : Module.Dual ℝ a) (z : P.kSub), z ∈ P.kRootSpace a lam →
      (z : g) ∈ P.rootSpace a lam ⊔ P.rootSpace a (-lam) := fun lam z hz ↦ by
    rw [P.rootSpace_sup_neg_eq_pRootSpace_sup_kRootSpace ha lam]
    exact Submodule.mem_sup_right ⟨z, hz, rfl⟩
  have hmem_0 : ∀ z : P.kSub, z ∈ P.centralizerK a → (z : g) ∈ P.rootSpace a 0 := fun z hz ↦ by
    rw [P.rootSpace_zero_eq_sup a]
    exact Submodule.mem_sup_left ⟨z, hz, rfl⟩
  rcases i with _ | ⟨lam, hlam⟩ <;> rcases j with _ | ⟨mu, hmu⟩
  · exact absurd rfl hij
  · have hmu0 : mu ≠ 0 := P.ne_zero_of_mem_roots (hpos.1 hmu)
    obtain ⟨v₁, hv₁, v₂, hv₂, hveq⟩ := Submodule.mem_sup.mp (hmem_g mu v hv)
    change ⟪(u : g), (v : g)⟫_ℝ = 0
    rw [← hveq, inner_add_right,
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hmu0.symm
        (hmem_0 u hu) hv₁,
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a)
        (neg_ne_zero.mpr hmu0).symm (hmem_0 u hu) hv₂, add_zero]
  · have hlam0 : lam ≠ 0 := P.ne_zero_of_mem_roots (hpos.1 hlam)
    obtain ⟨u₁, hu₁, u₂, hu₂, hueq⟩ := Submodule.mem_sup.mp (hmem_g lam u hu)
    change ⟪(u : g), (v : g)⟫_ℝ = 0
    rw [← hueq, inner_add_left,
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hlam0
        hu₁ (hmem_0 v hv),
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a)
        (neg_ne_zero.mpr hlam0) hu₂ (hmem_0 v hv), add_zero]
  · have hne1 : lam ≠ mu := fun h ↦ hij (congrArg some (Subtype.ext h))
    have hne2 : lam ≠ -mu := fun h ↦ hpos.2.1 mu hmu (h ▸ hlam)
    have hne3 : -lam ≠ mu := fun h ↦ hpos.2.1 lam hlam (h ▸ hmu)
    have hne4 : -lam ≠ -mu := fun h ↦ hne1 (neg_inj.mp h)
    obtain ⟨u₁, hu₁, u₂, hu₂, hueq⟩ := Submodule.mem_sup.mp (hmem_g lam u hu)
    obtain ⟨v₁, hv₁, v₂, hv₂, hveq⟩ := Submodule.mem_sup.mp (hmem_g mu v hv)
    change ⟪(u : g), (v : g)⟫_ℝ = 0
    rw [← hueq, ← hveq, inner_add_left, inner_add_right, inner_add_right,
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hne1 hu₁ hv₁,
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hne2 hu₁ hv₂,
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hne3 hu₂ hv₁,
      inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a) hne4 hu₂ hv₂]
    ring

/-- §2.5 decomposition `p = 𝔞 ⊕ ⨁_{λ ∈ Δ₊(𝔞)} p_λ`. -/
theorem iSup_pRootSpace_eq_top {a : Submodule ℝ P.p} (ha : P.IsCartanSubspace a)
    {DeltaPos : Finset (Module.Dual ℝ a)} (hpos : P.IsPositiveSystem a ha.isAbelian DeltaPos) :
    a ⊔ (⨆ lam ∈ DeltaPos, P.pRootSpace a lam) = ⊤ := by
  suffices h : P.centralizerP a ⊔ (⨆ lam ∈ DeltaPos, P.pRootSpace a lam) = ⊤ by
    rwa [P.centralizerP_eq_self ha] at h
  rw [eq_top_iff]
  intro y _
  have hy_proj : P.projP (y : g) = y := Subtype.ext (P.coe_projP_of_mem_p y.2)
  rw [← hy_proj]
  have htop : (y : g) ∈ P.rootSpace a 0 ⊔ (⨆ lam ∈ P.roots a ha.isAbelian, P.rootSpace a lam) := by
    rw [P.iSup_rootSpace_eq_top a ha.isAbelian]; exact Submodule.mem_top
  have hmap_le :
      (P.rootSpace a 0 ⊔ (⨆ lam ∈ P.roots a ha.isAbelian, P.rootSpace a lam)).map P.projP ≤
      P.centralizerP a ⊔ (⨆ lam ∈ DeltaPos, P.pRootSpace a lam) := by
    rw [Submodule.map_sup, Submodule.map_iSup]
    refine sup_le ?_ (iSup_le fun lam ↦ ?_)
    · rw [P.rootSpace_zero_eq_sup a, Submodule.map_sup]
      refine sup_le ?_ ?_
      · rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩
        change P.projP (z : g) ∈ _
        rw [P.projP_of_mem_kSub z.2]; exact zero_mem _
      · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        change P.projP (w : g) ∈ _
        have hw_eq : P.projP (w : g) = w := Subtype.ext (P.coe_projP_of_mem_p w.2)
        rw [hw_eq]; exact Submodule.mem_sup_left hw
    · rw [Submodule.map_iSup]
      refine iSup_le fun hlam ↦ ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      have hp := (P.projP_and_projK_mem_of_mem_rootSpace a lam hξ).1
      rcases hpos.2.2 lam hlam with h1 | h2
      · exact Submodule.mem_sup_right (le_biSup (P.pRootSpace a) h1 hp)
      · rw [← P.pRootSpace_neg] at hp
        exact Submodule.mem_sup_right (le_biSup (P.pRootSpace a) h2 hp)
  exact hmap_le ⟨(y : g), htop, rfl⟩

/-- §2.5 decomposition `k = 𝔪 ⊕ ⨁_{λ ∈ Δ₊(𝔞)} k_λ`. -/
theorem iSup_kRootSpace_eq_top {a : Submodule ℝ P.p} (ha : P.IsAbelianSubspace a)
    {DeltaPos : Finset (Module.Dual ℝ a)} (hpos : P.IsPositiveSystem a ha DeltaPos) :
    P.centralizerK a ⊔ (⨆ lam ∈ DeltaPos, P.kRootSpace a lam) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz_proj : P.projK (z : g) = z := Subtype.ext (P.coe_projK_of_mem_kSub z.2)
  rw [← hz_proj]
  have htop : (z : g) ∈ P.rootSpace a 0 ⊔ (⨆ lam ∈ P.roots a ha, P.rootSpace a lam) := by
    rw [P.iSup_rootSpace_eq_top a ha]; exact Submodule.mem_top
  have hmap_le : (P.rootSpace a 0 ⊔ (⨆ lam ∈ P.roots a ha, P.rootSpace a lam)).map P.projK ≤
      P.centralizerK a ⊔ (⨆ lam ∈ DeltaPos, P.kRootSpace a lam) := by
    rw [Submodule.map_sup, Submodule.map_iSup]
    refine sup_le ?_ (iSup_le fun lam ↦ ?_)
    · rw [P.rootSpace_zero_eq_sup a, Submodule.map_sup]
      refine sup_le ?_ ?_
      · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        change P.projK (w : g) ∈ _
        have hw_eq : P.projK (w : g) = w := Subtype.ext (P.coe_projK_of_mem_kSub w.2)
        rw [hw_eq]; exact Submodule.mem_sup_left hw
      · rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
        change P.projK (y : g) ∈ _
        rw [P.projK_of_mem_p y.2]; exact zero_mem _
    · rw [Submodule.map_iSup]
      refine iSup_le fun hlam ↦ ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      have hk := (P.projP_and_projK_mem_of_mem_rootSpace a lam hξ).2
      rcases hpos.2.2 lam hlam with h1 | h2
      · exact Submodule.mem_sup_right (le_biSup (P.kRootSpace a) h1 hk)
      · rw [← P.kRootSpace_neg] at hk
        exact Submodule.mem_sup_right (le_biSup (P.kRootSpace a) h2 hk)
  exact hmap_le ⟨(z : g), htop, rfl⟩

/-- §2.5 dimension formula `dim p = dim 𝔞 + ∑_{λ ∈ Δ₊} μ(λ)`. -/
theorem finrank_p_eq_add_sum_multiplicity {a : Submodule ℝ P.p} (ha : P.IsCartanSubspace a)
    {DeltaPos : Finset (Module.Dual ℝ a)} (hpos : P.IsPositiveSystem a ha.isAbelian DeltaPos) :
    Module.finrank ℝ P.p = Module.finrank ℝ a + ∑ lam ∈ DeltaPos, P.multiplicity a lam := by
  let W : Option ↥DeltaPos → Submodule ℝ P.p :=
    fun | none => P.centralizerP a | some lam => P.pRootSpace a lam.1
  have hspan : (⨆ i ∈ (Finset.univ : Finset (Option ↥DeltaPos)), W i) = ⊤ := by
    have heq : (⨆ i ∈ (Finset.univ : Finset (Option ↥DeltaPos)), W i) =
        P.centralizerP a ⊔ (⨆ lam ∈ DeltaPos, P.pRootSpace a lam) := by
      refine le_antisymm (iSup₂_le fun i _ ↦ ?_) (sup_le ?_ (iSup₂_le fun lam hlam ↦ ?_))
      · rcases i with _ | ⟨lam, hlam⟩
        · exact le_sup_left
        · exact le_trans (le_biSup (P.pRootSpace a) hlam) le_sup_right
      · exact le_biSup W (Finset.mem_univ none)
      · exact le_biSup W (Finset.mem_univ (some ⟨lam, hlam⟩))
    rw [heq, P.centralizerP_eq_self ha]
    exact P.iSup_pRootSpace_eq_top ha hpos
  have hcent : Module.finrank ℝ (P.centralizerP a) = Module.finrank ℝ a := by
    rw [P.centralizerP_eq_self ha]
  rw [finrank_eq_sum_of_pairwise_orthogonal Finset.univ W
    (P.pairwise_orthogonal_pRootSpace hpos) hspan, Fintype.sum_option]
  change Module.finrank ℝ (P.centralizerP a) +
      ∑ i : ↥DeltaPos, Module.finrank ℝ (P.pRootSpace a i.1) = _
  rw [hcent, Finset.univ_eq_attach]
  congr 1
  rw [← DeltaPos.sum_attach (fun lam ↦ P.multiplicity a lam)]
  exact Finset.sum_congr rfl fun lam _ ↦
    P.finrank_pRootSpace_eq_multiplicity ha.isAbelian (P.ne_zero_of_mem_roots (hpos.1 lam.2))

/-- §2.5 dimension formula `dim k = dim 𝔪 + ∑_{λ ∈ Δ₊} μ(λ)`. -/
theorem finrank_kSub_eq_add_sum_multiplicity {a : Submodule ℝ P.p} (ha : P.IsAbelianSubspace a)
    {DeltaPos : Finset (Module.Dual ℝ a)} (hpos : P.IsPositiveSystem a ha DeltaPos) :
    Module.finrank ℝ P.kSub =
      Module.finrank ℝ (P.centralizerK a) + ∑ lam ∈ DeltaPos, P.multiplicity a lam := by
  let W : Option ↥DeltaPos → Submodule ℝ P.kSub :=
    fun | none => P.centralizerK a | some lam => P.kRootSpace a lam.1
  have hspan : (⨆ i ∈ (Finset.univ : Finset (Option ↥DeltaPos)), W i) = ⊤ := by
    have heq : (⨆ i ∈ (Finset.univ : Finset (Option ↥DeltaPos)), W i) =
        P.centralizerK a ⊔ (⨆ lam ∈ DeltaPos, P.kRootSpace a lam) := by
      refine le_antisymm (iSup₂_le fun i _ ↦ ?_) (sup_le ?_ (iSup₂_le fun lam hlam ↦ ?_))
      · rcases i with _ | ⟨lam, hlam⟩
        · exact le_sup_left
        · exact le_trans (le_biSup (P.kRootSpace a) hlam) le_sup_right
      · exact le_biSup W (Finset.mem_univ none)
      · exact le_biSup W (Finset.mem_univ (some ⟨lam, hlam⟩))
    rw [heq]
    exact P.iSup_kRootSpace_eq_top ha hpos
  rw [finrank_eq_sum_of_pairwise_orthogonal Finset.univ W
    (P.pairwise_orthogonal_kRootSpace hpos) hspan, Fintype.sum_option]
  dsimp only [W]
  rw [Finset.univ_eq_attach]
  congr 1
  rw [← DeltaPos.sum_attach (fun lam ↦ P.multiplicity a lam)]
  exact Finset.sum_congr rfl fun lam _ ↦
    P.finrank_kRootSpace_eq_multiplicity ha (P.ne_zero_of_mem_roots (hpos.1 lam.2))

/-- §2.5 characteristic polynomial of `ad x` (`x ∈ 𝔞`):
`det(t I_g - ad x) = t^{dim 𝔪 + dim 𝔞} ∏_{λ ∈ Δ(𝔞)} (t - λ(x))^{μ(λ)}`. -/
theorem charpoly_ad_eq {a : Submodule ℝ P.p} (ha : P.IsCartanSubspace a) (x : a) :
    (LieAlgebra.ad ℝ g (x.1 : g)).charpoly =
      Polynomial.X ^ (Module.finrank ℝ (P.centralizerK a) + Module.finrank ℝ a) *
        ∏ lam ∈ P.roots a ha.isAbelian,
          (Polynomial.X - Polynomial.C (lam x)) ^ P.multiplicity a lam := by
  let R := P.roots a ha.isAbelian
  let W : Option ↥R → Submodule ℝ g :=
    fun | none => P.rootSpace a 0 | some lam => P.rootSpace a lam.1
  let c : Option ↥R → ℝ := fun | none => 0 | some lam => lam.1 x
  have horth : ((Finset.univ : Finset (Option ↥R)) : Set (Option ↥R)).Pairwise
      fun i j ↦ ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℝ = 0 := by
    intro i _ j _ hij u hu v hv
    rcases i with _ | ⟨lam, hlam⟩ <;> rcases j with _ | ⟨mu, hmu⟩
    · exact absurd rfl hij
    · exact inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a)
        (P.ne_zero_of_mem_roots hmu).symm hu hv
    · exact inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a)
        (P.ne_zero_of_mem_roots hlam) hu hv
    · exact inner_eq_zero_of_mem_commutingWeightSpace (P.adFamily_isSymmetric a)
        (fun h ↦ hij (congrArg some (Subtype.ext h))) hu hv
  have hspan : (⨆ i ∈ (Finset.univ : Finset (Option ↥R)), W i) = ⊤ := by
    have heq : (⨆ i ∈ (Finset.univ : Finset (Option ↥R)), W i) =
        P.rootSpace a 0 ⊔ (⨆ lam ∈ R, P.rootSpace a lam) := by
      refine le_antisymm (iSup₂_le fun i _ ↦ ?_) (sup_le ?_ (iSup₂_le fun lam hlam ↦ ?_))
      · rcases i with _ | ⟨lam, hlam⟩
        · exact le_sup_left
        · exact le_trans (le_biSup (P.rootSpace a) hlam) le_sup_right
      · exact le_biSup W (Finset.mem_univ none)
      · exact le_biSup W (Finset.mem_univ (some ⟨lam, hlam⟩))
    rw [heq]
    exact P.iSup_rootSpace_eq_top a ha.isAbelian
  have hT : ∀ i ∈ (Finset.univ : Finset (Option ↥R)), ∀ u ∈ W i,
      LieAlgebra.ad ℝ g (x.1 : g) u = c i • u := by
    rintro (_ | ⟨lam, _⟩) _ u hu
    · simpa [c] using ((P.mem_rootSpace_iff a 0).mp hu) x
    · exact ((P.mem_rootSpace_iff a lam).mp hu) x
  rw [charpoly_eq_prod_pow_of_pairwise_orthogonal_smul Finset.univ W c horth hspan _ hT,
    Fintype.prod_option]
  dsimp only [W, c]
  rw [map_zero, sub_zero, P.finrank_rootSpace_zero ha, Finset.univ_eq_attach,
    ← R.prod_attach (fun lam ↦ (Polynomial.X - Polynomial.C (lam x)) ^ P.multiplicity a lam)]
  rfl

/-- §2.5 characteristic polynomial of `f(x)` (`x ∈ 𝔞`):
`det(t I_p - f(x)) = t^{dim 𝔞} ∏_{λ ∈ Δ₊(𝔞)} (t - λ(x)²)^{μ(λ)}`. -/
theorem charpoly_opF_eq {a : Submodule ℝ P.p} (ha : P.IsCartanSubspace a)
    {DeltaPos : Finset (Module.Dual ℝ a)} (hpos : P.IsPositiveSystem a ha.isAbelian DeltaPos)
    (x : a) :
    (P.opF x.1).charpoly =
      Polynomial.X ^ Module.finrank ℝ a *
        ∏ lam ∈ DeltaPos,
          (Polynomial.X - Polynomial.C ((lam x) ^ 2)) ^ P.multiplicity a lam := by
  let W : Option ↥DeltaPos → Submodule ℝ P.p :=
    fun | none => P.centralizerP a | some lam => P.pRootSpace a lam.1
  let c : Option ↥DeltaPos → ℝ := fun | none => 0 | some lam => (lam.1 x) ^ 2
  have hspan : (⨆ i ∈ (Finset.univ : Finset (Option ↥DeltaPos)), W i) = ⊤ := by
    have heq : (⨆ i ∈ (Finset.univ : Finset (Option ↥DeltaPos)), W i) =
        P.centralizerP a ⊔ (⨆ lam ∈ DeltaPos, P.pRootSpace a lam) := by
      refine le_antisymm (iSup₂_le fun i _ ↦ ?_) (sup_le ?_ (iSup₂_le fun lam hlam ↦ ?_))
      · rcases i with _ | ⟨lam, hlam⟩
        · exact le_sup_left
        · exact le_trans (le_biSup (P.pRootSpace a) hlam) le_sup_right
      · exact le_biSup W (Finset.mem_univ none)
      · exact le_biSup W (Finset.mem_univ (some ⟨lam, hlam⟩))
    rw [heq, P.centralizerP_eq_self ha]
    exact P.iSup_pRootSpace_eq_top ha hpos
  have hT : ∀ i ∈ (Finset.univ : Finset (Option ↥DeltaPos)), ∀ y ∈ W i, P.opF x.1 y = c i • y := by
    rintro (_ | ⟨lam, _⟩) _ y hy
    · apply Subtype.ext
      simp only [c, zero_smul, ZeroMemClass.coe_zero, coe_opF_apply]
      rw [hy x, lie_zero]
    · exact hy x
  have hcent : Module.finrank ℝ (P.centralizerP a) = Module.finrank ℝ a := by
    rw [P.centralizerP_eq_self ha]
  rw [charpoly_eq_prod_pow_of_pairwise_orthogonal_smul Finset.univ W c
      (P.pairwise_orthogonal_pRootSpace hpos) hspan _ hT,
    Fintype.prod_option]
  change (Polynomial.X - Polynomial.C 0) ^ Module.finrank ℝ (P.centralizerP a) *
      ∏ i : ↥DeltaPos,
        (Polynomial.X - Polynomial.C ((i.1 x) ^ 2)) ^ Module.finrank ℝ (P.pRootSpace a i.1) = _
  rw [map_zero, sub_zero, hcent, Finset.univ_eq_attach]
  congr 1
  rw [← DeltaPos.prod_attach (fun lam ↦
    (Polynomial.X - Polynomial.C ((lam x) ^ 2)) ^ P.multiplicity a lam)]
  refine Finset.prod_congr rfl fun lam _ ↦ ?_
  rw [P.finrank_pRootSpace_eq_multiplicity ha.isAbelian (P.ne_zero_of_mem_roots (hpos.1 lam.2))]

/-- §2.5 characteristic polynomial of `g(x)` (`x ∈ 𝔞`):
`det(t I_k - g(x)) = t^{dim 𝔪} ∏_{λ ∈ Δ₊(𝔞)} (t - λ(x)²)^{μ(λ)}`. -/
theorem charpoly_opG_eq {a : Submodule ℝ P.p} (ha : P.IsAbelianSubspace a)
    {DeltaPos : Finset (Module.Dual ℝ a)} (hpos : P.IsPositiveSystem a ha DeltaPos) (x : a) :
    (P.opG x.1).charpoly =
      Polynomial.X ^ Module.finrank ℝ (P.centralizerK a) *
        ∏ lam ∈ DeltaPos,
          (Polynomial.X - Polynomial.C ((lam x) ^ 2)) ^ P.multiplicity a lam := by
  let W : Option ↥DeltaPos → Submodule ℝ P.kSub :=
    fun | none => P.centralizerK a | some lam => P.kRootSpace a lam.1
  let c : Option ↥DeltaPos → ℝ := fun | none => 0 | some lam => (lam.1 x) ^ 2
  have hspan : (⨆ i ∈ (Finset.univ : Finset (Option ↥DeltaPos)), W i) = ⊤ := by
    have heq : (⨆ i ∈ (Finset.univ : Finset (Option ↥DeltaPos)), W i) =
        P.centralizerK a ⊔ (⨆ lam ∈ DeltaPos, P.kRootSpace a lam) := by
      refine le_antisymm (iSup₂_le fun i _ ↦ ?_) (sup_le ?_ (iSup₂_le fun lam hlam ↦ ?_))
      · rcases i with _ | ⟨lam, hlam⟩
        · exact le_sup_left
        · exact le_trans (le_biSup (P.kRootSpace a) hlam) le_sup_right
      · exact le_biSup W (Finset.mem_univ none)
      · exact le_biSup W (Finset.mem_univ (some ⟨lam, hlam⟩))
    rw [heq]
    exact P.iSup_kRootSpace_eq_top ha hpos
  have hT : ∀ i ∈ (Finset.univ : Finset (Option ↥DeltaPos)), ∀ z ∈ W i, P.opG x.1 z = c i • z := by
    rintro (_ | ⟨lam, _⟩) _ z hz
    · apply Subtype.ext
      simp only [c, zero_smul, ZeroMemClass.coe_zero, coe_opG_apply]
      rw [hz x, lie_zero]
    · exact hz x
  rw [charpoly_eq_prod_pow_of_pairwise_orthogonal_smul Finset.univ W c
      (P.pairwise_orthogonal_kRootSpace hpos) hspan _ hT,
    Fintype.prod_option]
  dsimp only [W, c]
  rw [map_zero, sub_zero, Finset.univ_eq_attach]
  congr 1
  rw [← DeltaPos.prod_attach (fun lam ↦
    (Polynomial.X - Polynomial.C ((lam x) ^ 2)) ^ P.multiplicity a lam)]
  refine Finset.prod_congr rfl fun lam _ ↦ ?_
  rw [P.finrank_kRootSpace_eq_multiplicity ha (P.ne_zero_of_mem_roots (hpos.1 lam.2))]

/-- The discriminant `D(x) = P_{dim p - dim 𝔞}(x)` of the symmetric pair `(g, k)` on `p` (§2.5). -/
noncomputable def discriminant (a : Submodule ℝ P.p) (x : P.p) : ℝ :=
  P.polyP (Module.finrank ℝ P.p - Module.finrank ℝ a) x

theorem discriminant_def (a : Submodule ℝ P.p) (x : P.p) :
    P.discriminant a x = P.polyP (Module.finrank ℝ P.p - Module.finrank ℝ a) x := by rfl

/-- §2.5 product formula on a Cartan subspace `𝔞`:
`D(x) = ∏_{λ ∈ Δ₊(𝔞)} λ(x)^{2 μ(λ)}`. -/
theorem discriminant_eq_prod_roots {a : Submodule ℝ P.p} (ha : P.IsCartanSubspace a)
    {DeltaPos : Finset (Module.Dual ℝ a)} (hpos : P.IsPositiveSystem a ha.isAbelian DeltaPos)
    (x : a) :
    P.discriminant a x.1 =
      ∏ lam ∈ DeltaPos, (lam x) ^ (2 * P.multiplicity a lam) := by
  have hle : Module.finrank ℝ a ≤ Module.finrank ℝ P.p := Submodule.finrank_le a
  have hdim := P.finrank_p_eq_add_sum_multiplicity ha hpos
  have hsum_eq : Module.finrank ℝ P.p - Module.finrank ℝ a =
      ∑ lam ∈ DeltaPos, P.multiplicity a lam := by omega
  rw [discriminant_def, polyP_def, show Module.finrank ℝ P.p -
    (Module.finrank ℝ P.p - Module.finrank ℝ a) = Module.finrank ℝ a by omega,
    P.charpoly_opF_eq ha hpos x]
  have hcoeff := Polynomial.coeff_X_pow_mul
    (∏ lam ∈ DeltaPos, (Polynomial.X - Polynomial.C ((lam x) ^ 2)) ^ P.multiplicity a lam)
    (Module.finrank ℝ a) 0
  rw [zero_add] at hcoeff
  rw [hcoeff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  have hprod : (∏ lam ∈ DeltaPos,
      Polynomial.eval 0 ((Polynomial.X - Polynomial.C ((lam x) ^ 2)) ^ P.multiplicity a lam)) =
      (-1 : ℝ) ^ (∑ lam ∈ DeltaPos, P.multiplicity a lam) *
        ∏ lam ∈ DeltaPos, (lam x) ^ (2 * P.multiplicity a lam) := by
    have hterm : ∀ lam ∈ DeltaPos,
        Polynomial.eval 0 ((Polynomial.X - Polynomial.C ((lam x) ^ 2)) ^ P.multiplicity a lam) =
          (-1 : ℝ) ^ P.multiplicity a lam * (lam x) ^ (2 * P.multiplicity a lam) := by
      intro lam _
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        zero_sub]
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hneg1 : (-1 : ℝ) * -1 = 1 := by norm_num
  rw [hprod, ← hsum_eq, ← mul_assoc, ← mul_pow, hneg1, one_pow, one_mul]

/-- `(ker ad x) ∩ p` has the same dimension as `ker A(x) = ker f(x)` (§2.5). -/
theorem finrank_ker_ad_inf_p_eq_finrank_ker_mapA (x : P.p) :
    Module.finrank ℝ ↥(LinearMap.ker (LieAlgebra.ad ℝ g (x : g)) ⊓ P.p) =
      Module.finrank ℝ (LinearMap.ker (P.mapA x)) := by
  let e : ↥(LinearMap.ker (LieAlgebra.ad ℝ g (x : g)) ⊓ P.p) ≃ₗ[ℝ] LinearMap.ker (P.mapA x) :=
    { toFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, Subtype.ext <| by
        rw [P.coe_mapA_apply, ZeroMemClass.coe_zero]
        exact y.2.1⟩
      invFun := fun y ↦ ⟨(y.1 : g), ⟨by
        have hy := congrArg (fun z : P.kSub ↦ (z : g)) y.2
        rwa [P.coe_mapA_apply, ZeroMemClass.coe_zero] at hy, y.1.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq

/-- §2.5 regular element of `p`: `dim ((ker ad x) ∩ p) = dim 𝔞`. -/
def IsRegular (a : Submodule ℝ P.p) (x : P.p) : Prop :=
  Module.finrank ℝ ↥(LinearMap.ker (LieAlgebra.ad ℝ g (x : g)) ⊓ P.p) = Module.finrank ℝ a

/-- On a Cartan subspace `𝔞`, `x ∈ 𝔞` is regular iff `D(x) ≠ 0`, iff `λ(x) ≠ 0` for all roots
`λ ∈ Δ(𝔞)` (`main.tex:1165-1169`). -/
theorem isRegular_on_cartan_iff {a : Submodule ℝ P.p} (ha : P.IsCartanSubspace a)
    {DeltaPos : Finset (Module.Dual ℝ a)} (hpos : P.IsPositiveSystem a ha.isAbelian DeltaPos)
    (x : a) :
    (P.IsRegular a x.1 ↔ P.discriminant a x.1 ≠ 0) ∧
      (P.discriminant a x.1 ≠ 0 ↔ ∀ lam ∈ P.roots a ha.isAbelian, lam x ≠ 0) := by
  have hle_a : a ≤ LinearMap.ker (P.mapA x.1) := fun y hy ↦
    Subtype.ext <| by rw [P.coe_mapA_apply, ZeroMemClass.coe_zero]; exact ha.1 x.1 x.2 y hy
  have hker_ge : Module.finrank ℝ a ≤ Module.finrank ℝ (LinearMap.ker (P.mapA x.1)) :=
    Submodule.finrank_mono hle_a
  have hle_p : Module.finrank ℝ a ≤ Module.finrank ℝ P.p := Submodule.finrank_le a
  have hrk := LinearMap.finrank_range_add_finrank_ker (P.opF x.1)
  rw [P.ker_opF_eq_ker_mapA x.1] at hrk
  have hreg_iff : P.IsRegular a x.1 ↔ P.discriminant a x.1 ≠ 0 := by
    rw [IsRegular, P.finrank_ker_ad_inf_p_eq_finrank_ker_mapA, discriminant_def]
    have hzero_iff := P.polyP_eq_zero_iff_finrank_range_opF_lt (x := x.1)
      (Nat.sub_le (Module.finrank ℝ P.p) (Module.finrank ℝ a))
    constructor
    · intro hker hpoly0
      have hlt := hzero_iff.mp hpoly0
      omega
    · intro hne
      have hge : Module.finrank ℝ P.p - Module.finrank ℝ a ≤
          Module.finrank ℝ (LinearMap.range (P.opF x.1)) :=
        le_of_not_gt (mt hzero_iff.mpr hne)
      omega
  refine ⟨hreg_iff, ?_⟩
  rw [P.discriminant_eq_prod_roots ha hpos x, Finset.prod_ne_zero_iff]
  constructor
  · intro hprod lam hlam
    rcases hpos.2.2 lam hlam with h1 | h2
    · intro hx0
      have hpos_m : 2 * P.multiplicity a lam ≠ 0 :=
        mul_ne_zero two_ne_zero (P.multiplicity_pos_of_mem_roots hlam).ne'
      exact hprod lam h1 (by rw [hx0, zero_pow hpos_m])
    · intro hx0
      have hpos_m : 2 * P.multiplicity a (-lam) ≠ 0 :=
        mul_ne_zero two_ne_zero (P.multiplicity_pos_of_mem_roots (hpos.1 h2)).ne'
      exact hprod (-lam) h2 (by rw [LinearMap.neg_apply, hx0, neg_zero, zero_pow hpos_m])
  · intro hall lam hlam
    exact pow_ne_zero _ (hall lam (hpos.1 hlam))

/-- Openness and density of `𝔞_reg = {x ∈ 𝔞 | ∀ λ ∈ Δ(𝔞), λ(x) ≠ 0}` in `𝔞`. -/
theorem isOpen_and_dense_regularInCartan {a : Submodule ℝ P.p} (ha : P.IsAbelianSubspace a) :
    IsOpen {x : a | ∀ lam ∈ P.roots a ha, lam x ≠ 0} ∧
      Dense {x : a | ∀ lam ∈ P.roots a ha, lam x ≠ 0} :=
  isOpen_and_dense_forall_dual_ne_zero (P.roots a ha) fun _ hlam ↦ P.ne_zero_of_mem_roots hlam

theorem dense_regularInCartan {a : Submodule ℝ P.p} (ha : P.IsAbelianSubspace a) :
    Dense {x : a | ∀ lam ∈ P.roots a ha, lam x ≠ 0} :=
  (P.isOpen_and_dense_regularInCartan ha).2

theorem exists_regular_in_cartan {a : Submodule ℝ P.p} (ha : P.IsAbelianSubspace a) :
    ∃ x : a, ∀ lam ∈ P.roots a ha, lam x ≠ 0 :=
  (P.dense_regularInCartan ha).nonempty

/-! ### §2.4 Symmetric spaces of maximal rank (`main.tex:1043-1070`) -/

/-- For an abelian subspace `𝔞 ⊆ p`, its Lie normalizer in `g` equals its centralizer `g_0`. -/
theorem normalizer_eq_rootSpace_zero {a : Submodule ℝ P.p} (ha : P.IsAbelianSubspace a) (ξ : g) :
    (∀ x : a, ⁅(x.1 : g), ξ⁆ ∈ a.map P.p.subtype) ↔ ξ ∈ P.rootSpace a 0 := by
  rw [P.mem_rootSpace_iff]
  constructor
  · intro h x
    obtain ⟨y, hy, hy_eq⟩ := h x
    change (y : g) = ⁅(x.1 : g), ξ⁆ at hy_eq
    have h0 : ⟪(y : g), (y : g)⟫_ℝ = 0 := by
      calc ⟪(y : g), (y : g)⟫_ℝ = ⟪⁅(x.1 : g), ξ⁆, (y : g)⟫_ℝ := by rw [hy_eq]
        _ = ⟪ξ, ⁅(x.1 : g), (y : g)⁆⟫_ℝ :=
            P.inner_bracket_selfAdjoint (x.1 : g) ξ (y : g) (P.mem_p.mp x.1.2)
        _ = 0 := by rw [ha x.1 x.2 y hy, inner_zero_right]
    simp [← hy_eq, inner_self_eq_zero.mp h0]
  · intro h x
    have h0 : ⁅(x.1 : g), ξ⁆ = 0 := by simpa using h x
    rw [h0]; exact zero_mem _

/-- A Cartan subspace `𝔞 ⊆ p` is self-centralizing (hence self-normalizing, i.e. a Cartan
subalgebra of `g`) if and only if `𝔪 = centralizerK(𝔞) = ⊥` (§2.4). -/
theorem rootSpace_zero_eq_cartan_iff {a : Submodule ℝ P.p} (ha : P.IsCartanSubspace a) :
    P.rootSpace a 0 = a.map P.p.subtype ↔ P.centralizerK a = ⊥ := by
  rw [P.rootSpace_zero_eq_sup a, P.centralizerP_eq_self ha]
  constructor
  · intro heq
    rw [eq_bot_iff]
    intro z hz
    have hmem : (z : g) ∈ a.map P.p.subtype :=
      heq ▸ Submodule.mem_sup_left ⟨z, hz, rfl⟩
    obtain ⟨y, _, hyz⟩ := hmem
    have h0 : (z : g) = 0 :=
      Submodule.disjoint_def.mp P.isCompl_kSub_p.disjoint (z : g) z.2 (hyz ▸ y.2)
    exact Subtype.ext h0
  · intro hbot
    rw [hbot, Submodule.map_bot, bot_sup_eq]

/-- §2.4 (`main.tex:1065-1070`, first equivalence): a Cartan subspace `𝔞` is a Cartan subalgebra
of `g` (`𝔪 = ⊥`) if and only if `B(x) : k → p` is injective on `𝔞_reg` (equivalently, injective
for at least one `x ∈ 𝔞`). -/
theorem centralizerK_eq_bot_iff_exists_injective_mapB {a : Submodule ℝ P.p}
    (ha : P.IsCartanSubspace a) :
    P.centralizerK a = ⊥ ↔ ∃ x : a, Function.Injective (P.mapB x.1) := by
  obtain ⟨DeltaPos, hpos⟩ := P.exists_positiveRoots a ha.isAbelian
  constructor
  · intro hbot
    obtain ⟨x₀, hx₀⟩ := P.exists_regular_in_cartan ha.isAbelian
    refine ⟨x₀, ?_⟩
    have hreg : P.IsRegular a x₀.1 :=
      (P.isRegular_on_cartan_iff ha hpos x₀).1.mpr
        ((P.isRegular_on_cartan_iff ha hpos x₀).2.mpr hx₀)
    have hkerA : Module.finrank ℝ (LinearMap.ker (P.mapA x₀.1)) = Module.finrank ℝ a := by
      rwa [← P.finrank_ker_ad_inf_p_eq_finrank_ker_mapA]
    have hrkF := LinearMap.finrank_range_add_finrank_ker (P.opF x₀.1)
    rw [P.ker_opF_eq_ker_mapA, hkerA, P.finrank_range_opF_eq_finrank_range_mapB] at hrkF
    have hdimP := P.finrank_p_eq_add_sum_multiplicity ha hpos
    have hdimK := P.finrank_kSub_eq_add_sum_multiplicity ha.isAbelian hpos
    rw [hbot, finrank_bot, zero_add] at hdimK
    have hrkB := LinearMap.finrank_range_add_finrank_ker (P.mapB x₀.1)
    have hkerB0 : Module.finrank ℝ (LinearMap.ker (P.mapB x₀.1)) = 0 := by omega
    rwa [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  · rintro ⟨x, hinj⟩
    rw [eq_bot_iff]
    intro z hz
    have h0 : P.mapB x.1 z = 0 := Subtype.ext <| by
      rw [P.coe_mapB_apply, ZeroMemClass.coe_zero]
      exact hz x
    exact hinj (h0.trans (map_zero _).symm)

/-- §2.4 (`main.tex:1065-1070`, second equivalence): `𝔪 = ⊥` if and only if `det g(x)` is not
identically zero on `𝔞`. -/
theorem centralizerK_eq_bot_iff_exists_det_opG_ne_zero {a : Submodule ℝ P.p}
    (ha : P.IsCartanSubspace a) :
    P.centralizerK a = ⊥ ↔ ∃ x : a, LinearMap.det (P.opG x.1) ≠ 0 := by
  rw [P.centralizerK_eq_bot_iff_exists_injective_mapB ha]
  refine exists_congr fun x ↦ ?_
  rw [← LinearMap.ker_eq_bot, ← P.ker_opG_eq_ker_mapB x.1, LinearMap.ker_eq_bot]
  let b := Module.finBasis ℝ P.kSub
  constructor
  · intro hinj hdet0
    have hbij : Function.Bijective (P.opG x.1) := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let eqv : P.kSub ≃ₗ[ℝ] P.kSub := LinearEquiv.ofBijective (P.opG x.1) hbij
    have hmul : LinearMap.det (P.opG x.1) * LinearMap.det eqv.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : (P.opG x.1).comp eqv.symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        intro z
        exact eqv.apply_symm_apply z
      rw [hcomp, LinearMap.det_id]
    rw [hdet0, zero_mul] at hmul
    exact zero_ne_one hmul
  · intro hdet z₁ z₂ heq
    have hsub : P.opG x.1 (z₁ - z₂) = 0 := by rw [map_sub, heq, sub_self]
    by_contra hne
    have hv : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
    have hmat : (LinearMap.toMatrix b b (P.opG x.1)).mulVec (b.repr (z₁ - z₂)) = 0 := by
      rw [LinearMap.toMatrix_mulVec_repr, hsub, map_zero]
      rfl
    have hdet_mat : (LinearMap.toMatrix b b (P.opG x.1)).det ≠ 0 := by
      rwa [LinearMap.det_toMatrix]
    have hrepr0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_mat hmat
    have hb0 : b.repr (z₁ - z₂) = 0 := Finsupp.ext (congrFun hrepr0)
    exact hv (b.repr.injective (hb0.trans (map_zero _).symm))

/-- For any maximal-rank symmetric pair (`𝔪 = ⊥`), `D(x) = det g(x)` holds on ALL of `p`
(`main.tex:669, 1029`). -/
theorem discriminant_eq_det_opG_of_centralizerK_eq_bot {a : Submodule ℝ P.p}
    (ha : P.IsCartanSubspace a) (hbot : P.centralizerK a = ⊥) (x : P.p) :
    P.discriminant a x = LinearMap.det (P.opG x) := by
  obtain ⟨DeltaPos, hpos⟩ := P.exists_positiveRoots a ha.isAbelian
  have hdimP := P.finrank_p_eq_add_sum_multiplicity ha hpos
  have hdimK := P.finrank_kSub_eq_add_sum_multiplicity ha.isAbelian hpos
  rw [hbot, finrank_bot, zero_add] at hdimK
  have heq : Module.finrank ℝ P.p - Module.finrank ℝ a = Module.finrank ℝ P.kSub := by omega
  rw [discriminant_def, heq, P.polyP_eq_polyQ (by omega), P.polyQ_top_eq_det_opG]

/-! ### §2.7 Orbit tangent space `[k, x] = 𝔞ᗮ` and automatic gradient tangency -/

/-- For every `x ∈ 𝔞`, `[x, k] = range B(x)` is orthogonal to `𝔞` in `p`. -/
theorem range_mapB_le_orthogonal_cartan {a : Submodule ℝ P.p} (ha : P.IsAbelianSubspace a)
    (x : a) :
    LinearMap.range (P.mapB x.1) ≤ aᗮ := by
  rintro _ ⟨z, rfl⟩
  rw [Submodule.mem_orthogonal']
  intro y hy
  change ⟪((P.mapB x.1 z : P.p) : g), (y : g)⟫_ℝ = 0
  rw [P.coe_mapB_apply, real_inner_comm,
    ← P.inner_bracket_selfAdjoint (x.1 : g) (y : g) (z : g) (P.mem_p.mp x.1.2),
    ha x.1 x.2 y hy, inner_zero_left]

/-- §2.7 (`main.tex:1371-1375`): for every regular `x ∈ 𝔞_reg`, `[x, k] = 𝔞ᗮ` in `p`. -/
theorem range_mapB_eq_orthogonal_of_regular {a : Submodule ℝ P.p} (ha : P.IsCartanSubspace a)
    {x : a} (hreg : P.IsRegular a x.1) :
    LinearMap.range (P.mapB x.1) = aᗮ := by
  have hker : Module.finrank ℝ (LinearMap.ker (P.mapA x.1)) = Module.finrank ℝ a := by
    rwa [← P.finrank_ker_ad_inf_p_eq_finrank_ker_mapA]
  have hrk := LinearMap.finrank_range_add_finrank_ker (P.opF x.1)
  rw [P.ker_opF_eq_ker_mapA, hker, P.finrank_range_opF_eq_finrank_range_mapB] at hrk
  have horth_dim := Submodule.finrank_add_finrank_orthogonal a
  exact Submodule.eq_of_le_of_finrank_eq (P.range_mapB_le_orthogonal_cartan ha.isAbelian x)
    (by omega)

/-- §2.7 (`main.tex:1369-1384`): if `f : p → ℝ` has continuous gradient orthogonal to `[x, k]` at
every `x ∈ 𝔞`, then `∇f(x) ∈ 𝔞` for all `x ∈ 𝔞`. -/
theorem gradient_mem_cartan_of_mapB_orth {a : Submodule ℝ P.p} (ha : P.IsCartanSubspace a)
    {f : P.p → ℝ} (hcont : Continuous (gradient f))
    (horth : ∀ (x : a) (z : P.kSub), ⟪gradient f x.1, P.mapB x.1 z⟫_ℝ = 0) (x : a) :
    gradient f (x : P.p) ∈ a := by
  obtain ⟨DeltaPos, hpos⟩ := P.exists_positiveRoots a ha.isAbelian
  refine gradient_mem_of_dense_orth a hcont (P.dense_regularInCartan ha.isAbelian)
    (fun y hy v hv ↦ ?_) x
  have hreg : P.IsRegular a y.1 :=
    (P.isRegular_on_cartan_iff ha hpos y).1.mpr
      ((P.isRegular_on_cartan_iff ha hpos y).2.mpr hy)
  rw [← P.range_mapB_eq_orthogonal_of_regular ha hreg] at hv
  obtain ⟨z, rfl⟩ := hv
  exact horth y z

/-! ### §2.10 Conclusion: comparison of `D` and `φ` (`main.tex:1608-1620`) -/

/-- §2.10 (`main.tex:1615-1620`): on `𝔞`, `D(x) = ∏_{λ ∈ Δ₊} λ(x)^{2 μ(λ)}` is divisible by
`∏_{λ ∈ Δ₊} λ(x)²` (the root-square product of `φ`). -/
theorem discriminant_eq_prod_sq_mul {a : Submodule ℝ P.p} (ha : P.IsCartanSubspace a)
    {DeltaPos : Finset (Module.Dual ℝ a)} (hpos : P.IsPositiveSystem a ha.isAbelian DeltaPos)
    (x : a) :
    P.discriminant a x.1 =
      (∏ lam ∈ DeltaPos, (lam x) ^ 2) *
        ∏ lam ∈ DeltaPos, (lam x) ^ (2 * (P.multiplicity a lam - 1)) := by
  rw [P.discriminant_eq_prod_roots ha hpos x, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun lam hlam ↦ ?_
  have hm : 1 ≤ P.multiplicity a lam := P.multiplicity_pos_of_mem_roots (hpos.1 hlam)
  rw [← pow_add]
  congr 1
  omega

/-- §2.10 (`main.tex:1610-1613`): `D` and `∏_{λ ∈ Δ₊} λ²` cut out the exact same singular locus
on `𝔞`. -/
theorem discriminant_eq_zero_iff_prod_sq {a : Submodule ℝ P.p} (ha : P.IsCartanSubspace a)
    {DeltaPos : Finset (Module.Dual ℝ a)} (hpos : P.IsPositiveSystem a ha.isAbelian DeltaPos)
    (x : a) :
    P.discriminant a x.1 = 0 ↔ (∏ lam ∈ DeltaPos, (lam x) ^ 2) = 0 := by
  rw [P.discriminant_eq_prod_roots ha hpos x, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
  refine exists_congr fun lam ↦ and_congr_right fun hlam ↦ ?_
  have hm : 2 * P.multiplicity a lam ≠ 0 :=
    mul_ne_zero two_ne_zero (P.multiplicity_pos_of_mem_roots (hpos.1 hlam)).ne'
  rw [pow_eq_zero_iff hm, pow_eq_zero_iff two_ne_zero]

/-- §2.10 (`main.tex:1605`): when all root multiplicities equal `1`, `D(x) = ∏_{λ ∈ Δ₊} λ(x)²`
on `𝔞`. -/
theorem discriminant_eq_prod_sq_of_multiplicity_one {a : Submodule ℝ P.p}
    (ha : P.IsCartanSubspace a) {DeltaPos : Finset (Module.Dual ℝ a)}
    (hpos : P.IsPositiveSystem a ha.isAbelian DeltaPos)
    (hmult : ∀ lam ∈ DeltaPos, P.multiplicity a lam = 1) (x : a) :
    P.discriminant a x.1 = ∏ lam ∈ DeltaPos, (lam x) ^ 2 := by
  rw [P.discriminant_eq_prod_sq_mul ha hpos x]
  have h1 : (∏ lam ∈ DeltaPos, (lam x) ^ (2 * (P.multiplicity a lam - 1))) = 1 :=
    Finset.prod_eq_one fun lam hlam ↦ by simp [hmult lam hlam]
  rw [h1, mul_one]

end SymmetricLiePair

end Papers.arxiv_2107_08081
