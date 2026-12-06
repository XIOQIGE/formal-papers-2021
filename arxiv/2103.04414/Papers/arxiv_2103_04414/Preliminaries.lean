module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EDUARDO SILVA, "Subshifts and colorings on
   ascending HNN-extensions of finitely generated abelian groups", arXiv:2103.04414v3,
   https://arxiv.org/abs/2103.04414, DOI: https://doi.org/10.1017/etds.2021.95. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FinitelyFrozen
public import PaperLib.Dynamics.SymbolicDynamics.AmenableEntropy
public import PaperLib.Dynamics.SymbolicDynamics.PeriodicSubshift
public import PaperLib.Dynamics.SymbolicDynamics.StronglyIrreducible
public import PaperLib.GroupTheory.BassSerre.AscendingHNN

/-!
# Preliminaries: Ascending HNN Normal Forms, $\mathrm{BS}(1, N)$ Cayley Geometry, and GCS

This module formalizes the group-theoretic, graph-theoretic, and symbolic-dynamical preliminaries of
Eduardo Silva, *Subshifts and colorings on ascending HNN-extensions of finitely generated abelian
groups* (`arXiv:2103.04414v3`):

1. **Britton normal form and ascending HNN normal form**: paper-level statements of Britton's lemma
   (`hnn_britton_normal_form`), iterated stable-letter commutation (`ascending_t_pow_mul_of`), and
   unique normal forms $t^{-j} g t^i$ in ascending HNN-extensions
   (`ascending_exists_unique_normalForm`).
2. **Right Cayley graph, $\mathbb{Z}$-sections, and sheets of $\mathrm{BS}(1, N)$**: standard
   generating set `bsGenSet N := {a 1 N, t 1 N}`, right Cayley graph `bsCayley N`, `4`-regularity
   and connectivity (`degree_bsCayley`, `connected_bsCayley`), commutation and grid-injectivity
   identities (`bs_a_zpow_mul_t_pow_mul_a`), $\mathbb{Z}$-sections `zSection`, and Cayley-graph
   sheets `bsSheet`.
3. **Graph-coloring subshifts and frozen colorings**: the proper $n$-coloring subshift
   `gcsSubshift N n` on $\mathrm{BS}(1, N)$, its equivalence `gcsSubshiftEquivColoring` with
   `(bsCayley N).Coloring (Fin n)`, finite-type presentation `isOfFiniteType_gcsSubshift`, locally
   admissible patterns `IsLocallyAdmissibleGCS`, and frozen colorings `IsFrozenGCS` bridged to
   `SimpleGraph.Coloring.IsFinitelyFrozen`.

## Main declarations

* `Papers.arxiv_2103_04414.hnn_britton_normal_form`
* `Papers.arxiv_2103_04414.ascending_t_pow_mul_of`
* `Papers.arxiv_2103_04414.ascending_exists_unique_normalForm`
* `Papers.arxiv_2103_04414.bsGenSet`, `Papers.arxiv_2103_04414.bsCayley`
* `Papers.arxiv_2103_04414.degree_bsCayley`, `Papers.arxiv_2103_04414.connected_bsCayley`
* `Papers.arxiv_2103_04414.bs_a_zpow_mul_t_pow_mul_a`
* `Papers.arxiv_2103_04414.zSection`, `Papers.arxiv_2103_04414.bsSheet`
* `Papers.arxiv_2103_04414.gcsSubshift`, `Papers.arxiv_2103_04414.gcsSubshiftEquivColoring`
* `Papers.arxiv_2103_04414.isOfFiniteType_gcsSubshift`
* `Papers.arxiv_2103_04414.IsLocallyAdmissibleGCS`, `Papers.arxiv_2103_04414.IsFrozenGCS`

## Source correspondence

* `Subshifts_and_colorings_on_ascending_HNN_extensions.tex` (`arXiv:2103.04414v3`):
  - Proposition 2.1: `hnn_britton_normal_form`.
  - Lemma 2.2: `ascending_t_pow_mul_of`.
  - Proposition 2.3: `ascending_exists_unique_normalForm`.
  - Section 2.3: `bsGenSet`, `bsCayley`, `degree_bsCayley`, `connected_bsCayley`,
    `zSection`, `bsSheet`.
  - Section 4: `gcsSubshift`, `gcsSubshiftEquivColoring`,
    `isOfFiniteType_gcsSubshift`, `IsLocallyAdmissibleGCS`, `IsFrozenGCS`.
-/

public section

namespace Papers.arxiv_2103_04414

open BaumslagSolitar Filter HNNExtension HNNExtension.Ascending Set SymbolicDynamics.FullShift
open scoped Topology

/-! ### 1. HNN-Extensions, Britton's Lemma, and Ascending Normal Form -/

section AscendingNormalForm

/-- Britton's normal-form theorem for HNN-extensions: given coset transversals `d` containing `1`,
every element of `HNNExtension G A B φ` is represented by a unique reduced normal word in
`HNNExtension.NormalWord d`. -/
theorem hnn_britton_normal_form {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (d : HNNExtension.NormalWord.TransversalPair G A B) (x : HNNExtension G A B φ) :
    ∃! w : HNNExtension.NormalWord d,
      (HNNExtension.NormalWord.equiv (φ := φ) d).symm w = x :=
  (HNNExtension.NormalWord.equiv (φ := φ) d).symm.bijective.existsUnique x

/-- Iterated commutation relation $t^j \iota(g) = \iota(\psi^j(g)) t^j$ in an ascending
HNN-extension $G *_\psi$. -/
theorem ascending_t_pow_mul_of {G : Type*} [Group G] {ψ : G →* G} (hψ : Function.Injective ψ)
    (g : G) (j : ℕ) :
    (HNNExtension.t : Ascending G ψ hψ) ^ j * HNNExtension.of g =
      HNNExtension.of (ψ^[j] g) * HNNExtension.t ^ j :=
  Ascending.t_pow_mul_of (hψ := hψ) j g

/-- Unique normal form $t^{-j} \iota(g) t^i$ for elements of an ascending HNN-extension $G *_\psi$
(generalizing from finitely generated abelian groups to arbitrary groups `G`). -/
theorem ascending_exists_unique_normalForm {G : Type*} [Group G] {ψ : G →* G}
    (hψ : Function.Injective ψ) (x : Ascending G ψ hψ) :
    ∃! p : ℕ × G × ℕ, (p.2.1 ∈ ψ.range → p.2.2 = 0 ∨ p.1 = 0) ∧
      ((HNNExtension.t : Ascending G ψ hψ) ^ p.1)⁻¹ *
        HNNExtension.of p.2.1 * HNNExtension.t ^ p.2.2 = x := by
  obtain ⟨w, hw, huniq⟩ := Ascending.exists_unique_normalForm (G := G) (ψ := ψ) (hψ := hψ) x
  refine ⟨(w.negExp, w.base, w.posExp), ⟨w.reduced, hw⟩, ?_⟩
  rintro ⟨j, g, i⟩ ⟨hred, heval⟩
  have heq : (⟨j, g, i, hred⟩ : Ascending.NormalForm G ψ) = w := huniq ⟨j, g, i, hred⟩ heval
  cases heq
  rfl

end AscendingNormalForm

/-! ### 2. Right Cayley Graph, $\mathbb{Z}$-Sections, and Sheets of $\mathrm{BS}(1, N)$ -/

section CayleyGeometry

/-- Standard two-element generating set `{a 1 N, t 1 N}` of `BaumslagSolitar 1 (N : ℤ)`. -/
def bsGenSet (N : ℕ) : Set (BaumslagSolitar 1 (N : ℤ)) :=
  {a 1 (N : ℤ), t 1 (N : ℤ)}

/-- Definitional expansion of `bsGenSet`. -/
theorem bsGenSet_def (N : ℕ) :
    bsGenSet N = {a 1 (N : ℤ), t 1 (N : ℤ)} := by rfl

@[simp, grind =]
theorem mem_bsGenSet_iff (N : ℕ) {g : BaumslagSolitar 1 (N : ℤ)} :
    g ∈ bsGenSet N ↔ g = a 1 (N : ℤ) ∨ g = t 1 (N : ℤ) := by rfl

/-- Right Cayley graph of `BaumslagSolitar 1 (N : ℤ)` with respect to `bsGenSet N`. -/
def bsCayley (N : ℕ) : SimpleGraph (BaumslagSolitar 1 (N : ℤ)) :=
  SimpleGraph.mulCayley (bsGenSet N)

/-- Definitional expansion of `bsCayley`. -/
theorem bsCayley_def (N : ℕ) :
    bsCayley N = SimpleGraph.mulCayley (bsGenSet N) := by rfl

@[simp, grind =]
theorem bsCayley_adj_iff (N : ℕ) (u v : BaumslagSolitar 1 (N : ℤ)) :
    (bsCayley N).Adj u v ↔
      u ≠ v ∧ (v = u * a 1 (N : ℤ) ∨ u = v * a 1 (N : ℤ) ∨
        v = u * t 1 (N : ℤ) ∨ u = v * t 1 (N : ℤ)) := by
  rw [bsCayley_def, SimpleGraph.mulCayley_adj']
  simp only [mem_bsGenSet_iff, exists_eq_or_imp, exists_eq_left]
  tauto

/-- The stable letter `t 1 (N : ℤ)` is never equal to `1`. -/
theorem t_ne_one_nat (N : ℕ) : t 1 (N : ℤ) ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun x ↦ Multiplicative.toAdd (exponentHom 1 (N : ℤ) x)) h
  simp at h1

/-- For `N ≠ 0`, the base generator `a 1 (N : ℤ)` is not equal to `1`. -/
theorem a_ne_one_of_nat_ne_zero {N : ℕ} (hN : N ≠ 0) : a 1 (N : ℤ) ≠ 1 :=
  a_ne_one_of_ne_zero (Nat.cast_ne_zero.mpr hN)

/-- For `2 ≤ N`, the four signed generators `a, a⁻¹, t, t⁻¹` are pairwise distinct and
nontrivial. -/
theorem bs_generators_pairwise_distinct {N : ℕ} (hN : 2 ≤ N) :
    let ga := a 1 (N : ℤ)
    let gb := t 1 (N : ℤ)
    ga ≠ 1 ∧ gb ≠ 1 ∧ ga ≠ ga⁻¹ ∧ gb ≠ gb⁻¹ ∧
      ga ≠ gb ∧ ga ≠ gb⁻¹ ∧ ga⁻¹ ≠ gb ∧ ga⁻¹ ≠ gb⁻¹ := by
  have hN0 : (N : ℤ) ≠ 0 := by omega
  have ha1 : a 1 (N : ℤ) ≠ 1 := a_ne_one_of_ne_zero hN0
  have hb1 : t 1 (N : ℤ) ≠ 1 := t_ne_one_nat N
  have ha_inv : a 1 (N : ℤ) ≠ (a 1 (N : ℤ))⁻¹ := fun h ↦ by
    have hpow : (a 1 (N : ℤ)) ^ (1 : ℤ) = (a 1 (N : ℤ)) ^ (-1 : ℤ) := by simpa using h
    have := injective_a_zpow hN0 hpow
    omega
  have hlev_ne {x y : BaumslagSolitar 1 (N : ℤ)}
      (h : Multiplicative.toAdd (exponentHom 1 (N : ℤ) x) ≠
        Multiplicative.toAdd (exponentHom 1 (N : ℤ) y)) : x ≠ y :=
    fun heq ↦ h (congrArg (fun z ↦ Multiplicative.toAdd (exponentHom 1 (N : ℤ) z)) heq)
  have hab : a 1 (N : ℤ) ≠ t 1 (N : ℤ) := hlev_ne (by simp)
  exact ⟨ha1, hb1, ha_inv, hlev_ne (by simp), hab, hlev_ne (by simp), hlev_ne (by simp),
    fun h ↦ hab (inv_injective h)⟩

/-- For `1 ≤ N`, adjacency in `bsCayley N` simplifies to right-multiplication by
`a, a⁻¹, t, t⁻¹`. -/
theorem bsCayley_adj_iff_signed {N : ℕ} (hN : 1 ≤ N) (u v : BaumslagSolitar 1 (N : ℤ)) :
    (bsCayley N).Adj u v ↔
      v = u * a 1 (N : ℤ) ∨ v = u * (a 1 (N : ℤ))⁻¹ ∨
        v = u * t 1 (N : ℤ) ∨ v = u * (t 1 (N : ℤ))⁻¹ := by
  have ha1 : a 1 (N : ℤ) ≠ 1 := a_ne_one_of_nat_ne_zero (by omega)
  have hb1 : t 1 (N : ℤ) ≠ 1 := t_ne_one_nat N
  rw [bsCayley_adj_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (eq_mul_inv_of_mul_eq h.symm))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (eq_mul_inv_of_mul_eq h.symm)))
  · rcases h with rfl | rfl | rfl | rfl
    · exact ⟨fun h ↦ ha1 (by simpa using h.symm), Or.inl rfl⟩
    · exact ⟨fun h ↦ ha1 (inv_eq_one.mp (by simpa using h.symm)), Or.inr (Or.inl (by simp))⟩
    · exact ⟨fun h ↦ hb1 (by simpa using h.symm), Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨fun h ↦ hb1 (inv_eq_one.mp (by simpa using h.symm)),
        Or.inr (Or.inr (Or.inr (by simp)))⟩

/-- `bsCayley N` is locally finite for every `N : ℕ`. -/
noncomputable instance instLocallyFiniteBsCayley (N : ℕ) : (bsCayley N).LocallyFinite := fun u ↦ by
  classical
  let S : Finset (BaumslagSolitar 1 (N : ℤ)) :=
    {u * a 1 (N : ℤ), u * (a 1 (N : ℤ))⁻¹, u * t 1 (N : ℤ), u * (t 1 (N : ℤ))⁻¹}
  have hsub : (bsCayley N).neighborSet u ⊆ (S : Set (BaumslagSolitar 1 (N : ℤ))) := fun v hv ↦ by
    rw [SimpleGraph.mem_neighborSet, bsCayley_adj_iff] at hv
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases hv.2 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (eq_mul_inv_of_mul_eq h.symm))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (eq_mul_inv_of_mul_eq h.symm)))
  exact ((Finset.finite_toSet S).subset hsub).fintype

/-- For `2 ≤ N`, the right Cayley graph `bsCayley N` is `4`-regular. -/
theorem degree_bsCayley {N : ℕ} (hN : 2 ≤ N) (u : BaumslagSolitar 1 (N : ℤ)) :
    (bsCayley N).degree u = 4 := by
  classical
  rcases bs_generators_pairwise_distinct hN with ⟨_, _, _, hb_inv, _, _, _, _⟩
  let S : Finset (BaumslagSolitar 1 (N : ℤ)) :=
    {u * a 1 (N : ℤ), u * (a 1 (N : ℤ))⁻¹, u * t 1 (N : ℤ), u * (t 1 (N : ℤ))⁻¹}
  have hnf : (bsCayley N).neighborFinset u = S := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, bsCayley_adj_iff_signed (by omega)]
    simp [S]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]
  have h1 : u * a 1 (N : ℤ) ∉ ({u * (a 1 (N : ℤ))⁻¹, u * t 1 (N : ℤ),
      u * (t 1 (N : ℤ))⁻¹} : Finset (BaumslagSolitar 1 (N : ℤ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, mul_right_inj]
    tauto
  have h2 : u * (a 1 (N : ℤ))⁻¹ ∉ ({u * t 1 (N : ℤ), u * (t 1 (N : ℤ))⁻¹} :
      Finset (BaumslagSolitar 1 (N : ℤ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, mul_right_inj]
    tauto
  have h3 : u * t 1 (N : ℤ) ≠ u * (t 1 (N : ℤ))⁻¹ := by simpa [mul_right_inj] using hb_inv
  simp only [S, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_pair h3]

/-- The right Cayley graph `bsCayley N` is connected for every `N : ℕ`. -/
theorem connected_bsCayley (N : ℕ) : (bsCayley N).Connected := by
  let hm (d : BaumslagSolitar 1 (N : ℤ)) : bsCayley N →g bsCayley N :=
    ⟨fun z ↦ d * z, fun {u v} huv ↦ by
      rw [bsCayley_def, SimpleGraph.mulCayley_adj_mul_iff_right]
      exact huv⟩
  have h1 : ∀ g : BaumslagSolitar 1 (N : ℤ), (bsCayley N).Reachable 1 g := fun g ↦
    Subgroup.closure_induction (p := fun x _ ↦ (bsCayley N).Reachable 1 x)
      (fun x hx ↦ by
        by_cases hx1 : x = 1
        · rw [hx1]
        · exact SimpleGraph.Adj.reachable <|
            (bsCayley_def N ▸ (SimpleGraph.mulCayley_adj' _ _ _).mpr
              ⟨Ne.symm hx1, x, hx, Or.inl (one_mul x)⟩))
      (SimpleGraph.Reachable.refl 1)
      (fun x y _ _ hx hy ↦ hx.trans <| by simpa [hm] using hy.map (hm x))
      (fun x _ hx ↦ by simpa [hm] using (hx.map (hm x⁻¹)).symm)
      (by rw [bsGenSet_def, closure_a_t]; exact Subgroup.mem_top g)
  exact SimpleGraph.Connected.mk fun u v ↦ (h1 u).symm.trans (h1 v)

/-- Fundamental one-step commutation relation `t * a = a ^ N * t` in `BaumslagSolitar 1 (N : ℤ)`. -/
theorem bs_t_mul_a (N : ℕ) :
    t 1 (N : ℤ) * a 1 (N : ℤ) = (a 1 (N : ℤ)) ^ (N : ℤ) * t 1 (N : ℤ) :=
  eq_mul_of_mul_inv_eq (by simpa using conj_t_a_zpow 1 (N : ℤ))

/-- Iterated commutation relation `t ^ i * a = a ^ (N ^ i) * t ^ i` in
`BaumslagSolitar 1 (N : ℤ)`. -/
theorem bs_t_pow_mul_a (N i : ℕ) :
    (t 1 (N : ℤ)) ^ i * a 1 (N : ℤ) =
      (a 1 (N : ℤ)) ^ ((N : ℤ) ^ i) * (t 1 (N : ℤ)) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep (k : ℤ) :
        t 1 (N : ℤ) * (a 1 (N : ℤ)) ^ k = (a 1 (N : ℤ)) ^ ((N : ℤ) * k) * t 1 (N : ℤ) := by
      have hconj := map_zpow (MulAut.conj (t 1 (N : ℤ))).toMonoidHom (a 1 (N : ℤ)) k
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hconj
      rw [show t 1 (N : ℤ) * a 1 (N : ℤ) * (t 1 (N : ℤ))⁻¹ = (a 1 (N : ℤ)) ^ (N : ℤ) by
        simpa using conj_t_a_zpow 1 (N : ℤ), ← zpow_mul] at hconj
      exact eq_mul_of_mul_inv_eq hconj
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, hstep, ← pow_succ', mul_assoc, ← pow_succ']

/-- Right-multiplication of `a ^ k * t ^ i` by `a` shifts the `a`-exponent by `N ^ i`. -/
theorem bs_a_zpow_mul_t_pow_mul_a (N i : ℕ) (k : ℤ) :
    (a 1 (N : ℤ)) ^ k * (t 1 (N : ℤ)) ^ i * a 1 (N : ℤ) =
      (a 1 (N : ℤ)) ^ (k + (N : ℤ) ^ i) * (t 1 (N : ℤ)) ^ i := by
  rw [mul_assoc, bs_t_pow_mul_a, ← mul_assoc, ← zpow_add]

/-- Right-multiplication of `a ^ k * t ^ i` by `a⁻¹` shifts the `a`-exponent by `-(N ^ i)`. -/
theorem bs_a_zpow_mul_t_pow_mul_a_inv (N i : ℕ) (k : ℤ) :
    (a 1 (N : ℤ)) ^ k * (t 1 (N : ℤ)) ^ i * (a 1 (N : ℤ))⁻¹ =
      (a 1 (N : ℤ)) ^ (k - (N : ℤ) ^ i) * (t 1 (N : ℤ)) ^ i := by
  symm
  apply eq_mul_inv_of_mul_eq
  rw [bs_a_zpow_mul_t_pow_mul_a, sub_add_cancel]

/-- For `N ≠ 0`, the map `(k, i) ↦ a ^ k * t ^ i` from `ℤ × ℕ` into `BaumslagSolitar 1 (N : ℤ)`
is injective. -/
theorem bs_a_zpow_mul_t_pow_injective {N : ℕ} (hN : N ≠ 0) :
    Function.Injective (fun p : ℤ × ℕ ↦ (a 1 (N : ℤ)) ^ p.1 * (t 1 (N : ℤ)) ^ p.2) := by
  intro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ h
  obtain ⟨u, _, hu⟩ := exists_unique_normalForm (Nat.cast_ne_zero.mpr hN)
    ((a 1 (N : ℤ)) ^ k₁ * (t 1 (N : ℤ)) ^ i₁)
  have h12 : ((0 : ℕ), k₁, i₁) = (0, k₂, i₂) :=
    (hu (0, k₁, i₁) ⟨fun _ ↦ Or.inr rfl, by simp⟩).trans
      (hu (0, k₂, i₂) ⟨fun _ ↦ Or.inr rfl, by simpa using h⟩).symm
  exact Prod.ext (congrArg (fun q ↦ q.2.1) h12) (congrArg (fun q ↦ q.2.2) h12)

/-- The $\mathbb{Z}$-section (or $a$-row) through `u : BaumslagSolitar 1 N`, defined as the left
coset `{ u * (a 1 N) ^ k | k : ℤ }`. -/
def zSection (N : ℤ) (u : BaumslagSolitar 1 N) : Set (BaumslagSolitar 1 N) :=
  Set.range fun k : ℤ ↦ u * (a 1 N) ^ k

/-- Definitional expansion of `zSection`. -/
theorem zSection_def (N : ℤ) (u : BaumslagSolitar 1 N) :
    zSection N u = Set.range (fun k : ℤ ↦ u * (a 1 N) ^ k) := by rfl

@[simp, grind =]
theorem mem_zSection_iff (N : ℤ) (u w : BaumslagSolitar 1 N) :
    w ∈ zSection N u ↔ ∃ k : ℤ, u * (a 1 N) ^ k = w := by rfl

/-- Every element of `BaumslagSolitar 1 N` lies in its own $\mathbb{Z}$-section. -/
theorem self_mem_zSection (N : ℤ) (u : BaumslagSolitar 1 N) : u ∈ zSection N u := by
  exact ⟨0, by simp⟩

/-- Right multiplication by `(a 1 N) ^ k` stays in the same $\mathbb{Z}$-section. -/
theorem mul_a_zpow_mem_zSection (N : ℤ) (u : BaumslagSolitar 1 N) (k : ℤ) :
    u * (a 1 N) ^ k ∈ zSection N u := by
  exact ⟨k, rfl⟩

/-- Any element belonging to `zSection N u` determines the same $\mathbb{Z}$-section as `u`. -/
theorem zSection_eq_of_mem {N : ℤ} {u w : BaumslagSolitar 1 N} (hw : w ∈ zSection N u) :
    zSection N w = zSection N u := by
  rcases (mem_zSection_iff N u w).mp hw with ⟨k₀, rfl⟩
  ext x
  simp only [mem_zSection_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k₀ + k, by rw [zpow_add, mul_assoc]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨-k₀ + k, by
      rw [zpow_add, zpow_neg, mul_assoc, ← mul_assoc ((a 1 N) ^ k₀), mul_inv_cancel, one_mul]⟩

/-- Every element in `zSection N u` has the same `t`-exponent (level) as `u`. -/
theorem toAdd_exponentHom_eq_of_mem_zSection {N : ℤ} {u w : BaumslagSolitar 1 N}
    (hw : w ∈ zSection N u) :
    Multiplicative.toAdd (exponentHom 1 N w) = Multiplicative.toAdd (exponentHom 1 N u) := by
  rcases (mem_zSection_iff N u w).mp hw with ⟨k, rfl⟩
  simp

/-- Under `oneMulEquivAscendingHNN hN`, $\mathbb{Z}$-sections in `BaumslagSolitar 1 N` correspond
to $G$-sections in `HNNExtension.Ascending (Multiplicative ℤ) (zpowMonoidHom N) _`. -/
theorem image_oneMulEquivAscendingHNN_zSection {N : ℤ} (hN : N ≠ 0) (u : BaumslagSolitar 1 N) :
    oneMulEquivAscendingHNN hN '' zSection N u =
      Ascending.gSection (oneMulEquivAscendingHNN hN u) := by
  ext y
  simp only [Set.mem_image, mem_zSection_iff, Ascending.mem_gSection_iff]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨Multiplicative.ofAdd k, by rw [map_mul, oneMulEquivAscendingHNN_a_zpow]⟩
  · rintro ⟨g, rfl⟩
    refine ⟨u * (a 1 N) ^ Multiplicative.toAdd g, ⟨Multiplicative.toAdd g, rfl⟩, ?_⟩
    rw [map_mul, oneMulEquivAscendingHNN_a_zpow]
    rfl

/-- Upward branch prefix $\prod_{s=0}^{n-1} (a^{i_s} t)$ used to parametrize a sheet of the Cayley
graph of `BaumslagSolitar 1 N`. -/
def bsSheetPrefix (N : ℤ) (seq : ℕ → ℕ) : ℕ → BaumslagSolitar 1 N
  | 0 => 1
  | n + 1 => bsSheetPrefix N seq n * ((a 1 N) ^ (seq n : ℤ) * t 1 N)

@[simp]
theorem bsSheetPrefix_zero (N : ℤ) (seq : ℕ → ℕ) : bsSheetPrefix N seq 0 = 1 := by rfl

@[simp]
theorem bsSheetPrefix_succ (N : ℤ) (seq : ℕ → ℕ) (n : ℕ) :
    bsSheetPrefix N seq (n + 1) = bsSheetPrefix N seq n * ((a 1 N) ^ (seq n : ℤ) * t 1 N) := by rfl

/-- A *sheet* of the Cayley graph of `BaumslagSolitar 1 N` based at `g` along the upward branch
sequence `seq : ℕ → ℕ`, uniting the downward $\mathbb{Z}$-sections `g t^{-(n+1)} A` and the upward
$\mathbb{Z}$-sections `g (∏_{s < n} a^{seq s} t) A`. -/
def bsSheet (N : ℤ) (g : BaumslagSolitar 1 N) (seq : ℕ → ℕ) : Set (BaumslagSolitar 1 N) :=
  (⋃ n : ℕ, zSection N (g * ((t 1 N) ^ (n + 1))⁻¹)) ∪
    (⋃ n : ℕ, zSection N (g * bsSheetPrefix N seq n))

/-- Definitional expansion of `bsSheet`. -/
theorem bsSheet_def (N : ℤ) (g : BaumslagSolitar 1 N) (seq : ℕ → ℕ) :
    bsSheet N g seq =
      (⋃ n : ℕ, zSection N (g * ((t 1 N) ^ (n + 1))⁻¹)) ∪
        (⋃ n : ℕ, zSection N (g * bsSheetPrefix N seq n)) := by rfl

@[simp]
theorem mem_bsSheet_iff (N : ℤ) (g : BaumslagSolitar 1 N) (seq : ℕ → ℕ)
    {w : BaumslagSolitar 1 N} :
    w ∈ bsSheet N g seq ↔
      (∃ n : ℕ, w ∈ zSection N (g * ((t 1 N) ^ (n + 1))⁻¹)) ∨
        (∃ n : ℕ, w ∈ zSection N (g * bsSheetPrefix N seq n)) := by
  simp [bsSheet_def]

/-- Every basepoint `g` belongs to any sheet `bsSheet N g seq` based at `g`. -/
theorem self_mem_bsSheet (N : ℤ) (g : BaumslagSolitar 1 N) (seq : ℕ → ℕ) :
    g ∈ bsSheet N g seq :=
  (mem_bsSheet_iff N g seq).mpr (Or.inr ⟨0, by simpa using self_mem_zSection N g⟩)

end CayleyGeometry

/-! ### 3. Graph-Coloring Subshift `gcsSubshift` and Frozen Colorings `IsFrozenGCS` -/

section GraphColoringSubshift

/-- The graph-coloring subshift (GCS) of proper `n`-colorings of the right Cayley graph
`bsCayley N` of `BaumslagSolitar 1 (N : ℤ)`. -/
def gcsSubshift (N n : ℕ) : MulSubshift (Fin n) (BaumslagSolitar 1 (N : ℤ)) where
  carrier := {x : BaumslagSolitar 1 (N : ℤ) → Fin n |
    ∀ g : BaumslagSolitar 1 (N : ℤ), ∀ s ∈ bsGenSet N, x g ≠ x (g * s)}
  isClosed := by
    have heq : {x : BaumslagSolitar 1 (N : ℤ) → Fin n |
        ∀ g : BaumslagSolitar 1 (N : ℤ), ∀ s ∈ bsGenSet N, x g ≠ x (g * s)} =
        ⋂ (g : BaumslagSolitar 1 (N : ℤ)) (s ∈ bsGenSet N),
          (fun x : BaumslagSolitar 1 (N : ℤ) → Fin n ↦ (x g, x (g * s))) ⁻¹'
            {p : Fin n × Fin n | p.1 ≠ p.2} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    rw [heq]
    refine isClosed_iInter fun g ↦ isClosed_biInter fun s _ ↦ ?_
    exact (isClosed_discrete _).preimage ((continuous_apply g).prodMk (continuous_apply (g * s)))
  mapsTo g x hx h s hs := by
    simp only [mulShift_apply, ← mul_assoc]
    exact hx (g * h) s hs

/-- Definitional expansion of `gcsSubshift`. -/
theorem gcsSubshift_def (N n : ℕ) :
    (gcsSubshift N n : Set (BaumslagSolitar 1 (N : ℤ) → Fin n)) =
      {x : BaumslagSolitar 1 (N : ℤ) → Fin n |
        ∀ g : BaumslagSolitar 1 (N : ℤ), ∀ s ∈ bsGenSet N, x g ≠ x (g * s)} := by rfl

@[simp, grind =]
theorem mem_gcsSubshift_iff (N n : ℕ) {x : BaumslagSolitar 1 (N : ℤ) → Fin n} :
    x ∈ gcsSubshift N n ↔
      ∀ g : BaumslagSolitar 1 (N : ℤ),
        x g ≠ x (g * a 1 (N : ℤ)) ∧ x g ≠ x (g * t 1 (N : ℤ)) := by
  change (∀ g, ∀ s ∈ bsGenSet N, x g ≠ x (g * s)) ↔ _
  simp only [mem_bsGenSet_iff, forall_eq_or_imp, forall_eq]

/-- For `1 ≤ N`, a configuration belongs to `gcsSubshift N n` if and only if it is a proper
coloring of `bsCayley N`. -/
theorem mem_gcsSubshift_iff_forall_adj {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {x : BaumslagSolitar 1 (N : ℤ) → Fin n} :
    x ∈ gcsSubshift N n ↔ ∀ u v, (bsCayley N).Adj u v → x u ≠ x v := by
  rw [mem_gcsSubshift_iff]
  constructor
  · intro hx u v huv
    rcases (bsCayley_adj_iff_signed hN u v).mp huv with rfl | rfl | rfl | rfl
    · exact (hx u).1
    · simpa [mul_assoc] using ((hx (u * (a 1 (N : ℤ))⁻¹)).1).symm
    · exact (hx u).2
    · simpa [mul_assoc] using ((hx (u * (t 1 (N : ℤ))⁻¹)).2).symm
  · intro hx g
    exact ⟨hx g (g * a 1 (N : ℤ)) ((bsCayley_adj_iff_signed hN _ _).mpr (Or.inl rfl)),
      hx g (g * t 1 (N : ℤ)) ((bsCayley_adj_iff_signed hN _ _).mpr (Or.inr (Or.inr (Or.inl rfl))))⟩

/-- Canonical bijection identifying configurations of `gcsSubshift N n` with proper
`Fin n`-colorings of `bsCayley N` for `1 ≤ N`. -/
def gcsSubshiftEquivColoring {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    (gcsSubshift N n : Type) ≃ (bsCayley N).Coloring (Fin n) where
  toFun x := SimpleGraph.Coloring.mk x.1 fun {u v} huv ↦
    (mem_gcsSubshift_iff_forall_adj hN n).mp x.2 u v huv
  invFun c := ⟨c, (mem_gcsSubshift_iff_forall_adj hN n).mpr fun _ _ huv ↦ c.valid huv⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := DFunLike.ext _ _ fun _ ↦ rfl

@[simp, grind =]
theorem gcsSubshiftEquivColoring_apply {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    (x : gcsSubshift N n) (g : BaumslagSolitar 1 (N : ℤ)) :
    gcsSubshiftEquivColoring hN n x g = x.1 g := by rfl

@[simp, grind =]
theorem gcsSubshiftEquivColoring_symm_apply {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    (c : (bsCayley N).Coloring (Fin n)) (g : BaumslagSolitar 1 (N : ℤ)) :
    ((gcsSubshiftEquivColoring hN n).symm c).1 g = c g := by rfl

/-- For every `N : ℕ` and positive `n`, `gcsSubshift N n` is a subshift of finite type. -/
theorem isOfFiniteType_gcsSubshift (N n : ℕ) [NeZero n] :
    (gcsSubshift N n).IsOfFiniteType := by
  classical
  let edgePat (s : BaumslagSolitar 1 (N : ℤ)) (c : Fin n) :
      Pattern (Fin n) (BaumslagSolitar 1 (N : ℤ)) :=
    { config := fun h ↦ if h = 1 ∨ h = s then c else default
      support := {1, s}
      condition := fun h hh ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
        simp [hh.1, hh.2] }
  let W : Finset (BaumslagSolitar 1 (N : ℤ)) := {1, a 1 (N : ℤ), t 1 (N : ℤ)}
  let F : Set (Pattern (Fin n) (BaumslagSolitar 1 (N : ℤ))) :=
    {p | ∃ s ∈ bsGenSet N, ∃ c : Fin n, p = edgePat s c}
  have hwin : (gcsSubshift N n).HasWindow W := by
    refine ⟨F, fun p ⟨s, hs, _, hp⟩ h hh ↦ ?_, ?_⟩
    · rw [hp] at hh
      simp only [edgePat, Finset.mem_insert, Finset.mem_singleton] at hh
      simp only [W, Finset.mem_insert, Finset.mem_singleton]
      rcases (mem_bsGenSet_iff N).mp hs with rfl | rfl <;> tauto
    · ext x
      rw [mem_gcsSubshift_iff, MulSubshift.mem_ofForbidden_iff]
      constructor
      · rintro hx _ ⟨s, hs, c, rfl⟩ g hoc
        have h1 : x (g * 1) = c := by simpa [edgePat] using hoc 1 (by simp [edgePat])
        have hs' : x (g * s) = c := by simpa [edgePat] using hoc s (by simp [edgePat])
        rw [mul_one] at h1
        rcases (mem_bsGenSet_iff N).mp hs with rfl | rfl
        · exact (hx g).1 (h1.trans hs'.symm)
        · exact (hx g).2 (h1.trans hs'.symm)
      · intro hx g
        refine ⟨fun heq ↦ hx (edgePat (a 1 (N : ℤ)) (x g))
            ⟨a 1 (N : ℤ), by simp, x g, rfl⟩ g fun h hh ↦ ?_,
          fun heq ↦ hx (edgePat (t 1 (N : ℤ)) (x g))
            ⟨t 1 (N : ℤ), by simp, x g, rfl⟩ g fun h hh ↦ ?_⟩ <;>
          (simp only [edgePat, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
           rcases hh with rfl | rfl <;> simp [heq])
  exact hwin.isOfFiniteType

/-- A finite pattern `p : F → Fin n` is *locally admissible* for `gcsSubshift N n` if no two
`bsCayley N`-adjacent vertices in `F` share the same color. -/
def IsLocallyAdmissibleGCS (N n : ℕ) (F : Finset (BaumslagSolitar 1 (N : ℤ)))
    (p : F → Fin n) : Prop :=
  ∀ u v : F, (bsCayley N).Adj u.1 v.1 → p u ≠ p v

/-- Definitional expansion of `IsLocallyAdmissibleGCS`. -/
theorem isLocallyAdmissibleGCS_def (N n : ℕ) (F : Finset (BaumslagSolitar 1 (N : ℤ)))
    (p : F → Fin n) :
    IsLocallyAdmissibleGCS N n F p = ∀ u v : F, (bsCayley N).Adj u.1 v.1 → p u ≠ p v := by rfl

@[simp, grind =]
theorem isLocallyAdmissibleGCS_iff (N n : ℕ) {F : Finset (BaumslagSolitar 1 (N : ℤ))}
    {p : F → Fin n} :
    IsLocallyAdmissibleGCS N n F p ↔ ∀ u v : F, (bsCayley N).Adj u.1 v.1 → p u ≠ p v := by rfl

/-- For `1 ≤ N`, local admissibility on `F` is equivalent to avoiding monochromatic generator edges
inside `F`. -/
theorem isLocallyAdmissibleGCS_iff_gens {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {F : Finset (BaumslagSolitar 1 (N : ℤ))} {p : F → Fin n} :
    IsLocallyAdmissibleGCS N n F p ↔
      ∀ (u : BaumslagSolitar 1 (N : ℤ)) (hu : u ∈ F),
        ∀ s ∈ bsGenSet N, ∀ hus : u * s ∈ F, p ⟨u, hu⟩ ≠ p ⟨u * s, hus⟩ := by
  constructor
  · intro hp u hu s hs hus
    apply hp ⟨u, hu⟩ ⟨u * s, hus⟩
    rw [bsCayley_adj_iff_signed hN]
    rcases (mem_bsGenSet_iff N).mp hs with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  · intro hp ⟨u, huF⟩ ⟨v, hvF⟩ huv
    rcases (bsCayley_adj_iff_signed hN u v).mp huv with h | h | h | h
    · rw [show (⟨v, hvF⟩ : F) = ⟨u * a 1 (N : ℤ), h ▸ hvF⟩ from Subtype.ext h]
      exact hp u huF (a 1 (N : ℤ)) (by simp) (h ▸ hvF)
    · have hu : u = v * a 1 (N : ℤ) := by rw [h, mul_assoc, inv_mul_cancel, mul_one]
      rw [show (⟨u, huF⟩ : F) = ⟨v * a 1 (N : ℤ), hu ▸ huF⟩ from Subtype.ext hu]
      exact (hp v hvF (a 1 (N : ℤ)) (by simp) (hu ▸ huF)).symm
    · rw [show (⟨v, hvF⟩ : F) = ⟨u * t 1 (N : ℤ), h ▸ hvF⟩ from Subtype.ext h]
      exact hp u huF (t 1 (N : ℤ)) (by simp) (h ▸ hvF)
    · have hu : u = v * t 1 (N : ℤ) := by rw [h, mul_assoc, inv_mul_cancel, mul_one]
      rw [show (⟨u, huF⟩ : F) = ⟨v * t 1 (N : ℤ), hu ▸ huF⟩ from Subtype.ext hu]
      exact (hp v hvF (t 1 (N : ℤ)) (by simp) (hu ▸ huF)).symm

/-- Every globally admissible block of `gcsSubshift N n` on `F` is locally admissible. -/
theorem isLocallyAdmissibleGCS_of_mem_admissibleBlocks {N : ℕ} (hN : 1 ≤ N) {n : ℕ}
    {F : Finset (BaumslagSolitar 1 (N : ℤ))} {p : F → Fin n}
    (hp : p ∈ admissibleBlocks (gcsSubshift N n : Set (BaumslagSolitar 1 (N : ℤ) → Fin n)) F) :
    IsLocallyAdmissibleGCS N n F p := by
  rcases mem_admissibleBlocks_iff.mp hp with ⟨x, hx, rfl⟩
  intro u v huv
  exact (mem_gcsSubshift_iff_forall_adj hN n).mp hx u.1 v.1 huv

/-- A configuration `x` is a *frozen coloring* in `gcsSubshift N n` if `x ∈ gcsSubshift N n` and
every `y ∈ gcsSubshift N n` coinciding with `x` outside a nonempty finite subset of
`BaumslagSolitar 1 (N : ℤ)` equals `x`. -/
def IsFrozenGCS (N n : ℕ) (x : BaumslagSolitar 1 (N : ℤ) → Fin n) : Prop :=
  x ∈ gcsSubshift N n ∧
    ∀ y ∈ gcsSubshift N n,
      (∃ F : Finset (BaumslagSolitar 1 (N : ℤ)), F.Nonempty ∧ ∀ g ∉ F, x g = y g) → x = y

/-- Definitional expansion of `IsFrozenGCS`. -/
theorem isFrozenGCS_def (N n : ℕ) (x : BaumslagSolitar 1 (N : ℤ) → Fin n) :
    IsFrozenGCS N n x =
      (x ∈ gcsSubshift N n ∧
        ∀ y ∈ gcsSubshift N n,
          (∃ F : Finset (BaumslagSolitar 1 (N : ℤ)), F.Nonempty ∧ ∀ g ∉ F, x g = y g) → x = y) :=
  by rfl

@[simp, grind =]
theorem isFrozenGCS_iff (N n : ℕ) {x : BaumslagSolitar 1 (N : ℤ) → Fin n} :
    IsFrozenGCS N n x ↔
      x ∈ gcsSubshift N n ∧
        ∀ y ∈ gcsSubshift N n,
          (∃ F : Finset (BaumslagSolitar 1 (N : ℤ)), F.Nonempty ∧ ∀ g ∉ F, x g = y g) → x = y :=
  by rfl

/-- Characterization of `IsFrozenGCS` allowing arbitrary (possibly empty) finite supports `F`. -/
theorem isFrozenGCS_iff_finset (N n : ℕ) {x : BaumslagSolitar 1 (N : ℤ) → Fin n} :
    IsFrozenGCS N n x ↔
      x ∈ gcsSubshift N n ∧
        ∀ y ∈ gcsSubshift N n,
          (∃ F : Finset (BaumslagSolitar 1 (N : ℤ)), ∀ g ∉ F, x g = y g) → x = y := by
  rw [isFrozenGCS_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ⟨F, hF⟩ ↦ ?_, fun h y hy ⟨F, _, hF⟩ ↦ h y hy ⟨F, hF⟩⟩
  classical
  exact h y hy ⟨insert 1 F, Finset.insert_nonempty 1 F,
    fun g hg ↦ hF g fun hgF ↦ hg (Finset.mem_insert_of_mem hgF)⟩

/-- For `1 ≤ N`, `IsFrozenGCS N n x` is equivalent to `x ∈ gcsSubshift N n` and the corresponding
graph coloring `(gcsSubshiftEquivColoring hN n ⟨x, hx⟩)` being finitely frozen. -/
theorem isFrozenGCS_iff_isFinitelyFrozen {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {x : BaumslagSolitar 1 (N : ℤ) → Fin n} :
    IsFrozenGCS N n x ↔
      ∃ hx : x ∈ gcsSubshift N n, (gcsSubshiftEquivColoring hN n ⟨x, hx⟩).IsFinitelyFrozen := by
  rw [isFrozenGCS_iff_finset]
  constructor
  · rintro ⟨hx, hfr⟩
    refine ⟨hx, fun c' ⟨F, hF⟩ ↦ DFunLike.ext _ _ fun g ↦ ?_⟩
    let y := ((gcsSubshiftEquivColoring hN n).symm c').1
    have hy : y ∈ gcsSubshift N n := ((gcsSubshiftEquivColoring hN n).symm c').2
    have heq : x = y := hfr y hy ⟨F, fun u hu ↦ hF u hu⟩
    exact congrFun heq.symm g
  · rintro ⟨hx, hfr⟩
    refine ⟨hx, fun y hy ⟨F, hF⟩ ↦ funext fun g ↦ ?_⟩
    have heq := hfr (gcsSubshiftEquivColoring hN n ⟨y, hy⟩) ⟨F, fun u hu ↦ hF u hu⟩
    exact (DFunLike.congr_fun heq g).symm

end GraphColoringSubshift

end Papers.arxiv_2103_04414
