module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radha Kessar, Markus Linckelmann, "A block
   theoretic proof of Thompson's $A\times B$-Lemma", arXiv:2105.07954,
   https://arxiv.org/abs/2105.07954. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.BrauerBlock.BrauerThirdMain

/-!
# Unique-Block Criteria and Block Counting for Thompson's $A \times B$-Lemma

This module develops the modular block-theoretic results invoked in Radha Kessar and Markus
Linckelmann's block-theoretic proof of Thompson's $A \times B$-Lemma (`arXiv:2105.07954v1`):

1. **Unique-block characterizations and Brauer's Third Main Theorem inheritance**: over any field
   `F` and finite group `G`, `F[G]` has a unique block (`∀ b : F[G], Ring.IsBlockIdempotent b →
   b = 1`) if and only if `MonoidAlgebra.principalBlockIdempotent F G = 1`, and if and only if
   `Nat.card {b : F[G] // Ring.IsBlockIdempotent b} = 1`. When `F` has prime characteristic `p` and
   `Q ≤ G` is a `p`-subgroup, Brauer's Third Main Theorem implies that if `F[G]` has a unique
   block, then `F[C_G(Q)]` also has a unique block.
2. **Self-centralizing normal $p$-subgroups**: over any field `F` of prime characteristic `p` and
   finite group `G`, the Brauer homomorphism `MonoidAlgebra.brauerRestrict F N` at a normal
   `p`-subgroup `N ◁ G` annihilates no nonzero central idempotent of `F[G]`. Consequently, when
   `C_G(N) ≤ N`, `1` is the unique block idempotent of `F[G]`.
3. **Blocks of direct products $k[R \times A]$ with a $p$-group factor**: for a finite `p`-group
   `R` and any group `A` over a field `F` of characteristic `p`, inflation and projection along
   `A ↪ R × A ↠ A` induce an order isomorphism on central idempotents and a bijection between the
   block idempotents of `F[R × A]` and those of `F[A]`. Over an algebraically closed field `k` of
   characteristic `p`, if `A` is a finite `p'`-group (`¬ p ∣ Nat.card A`), the number of block
   idempotents of `k[R × A]` equals `Nat.card (ConjClasses A)` and
   `Nat.card (TauCeti.irreducibleCharacters K A)` (for any algebraically closed field `K` of
   characteristic zero); hence if `k[R × A]` has a unique block, `A` is trivial (`Subsingleton A`).
4. **Concrete non-vacuity and sharpness witness**: on `Equiv.Perm (Fin 3)` at `p = 3`, the normal
   `3`-subgroup `alternatingGroup (Fin 3)` is self-centralizing, so `(ZMod 3)[Equiv.Perm (Fin 3)]`
   has a unique block; by contrast, for `R = Multiplicative (ZMod 3)` and
   `A = Multiplicative (ZMod 2)` over `AlgebraicClosure (ZMod 3)`, the group algebra of `R × A` has
   exactly `2` block idempotents.

## Main declarations

* `Papers.arxiv_2105_07954.principalBlockIdempotent_eq_one_iff_forall_isBlockIdempotent`,
  `Papers.arxiv_2105_07954.natCard_isBlockIdempotent_eq_one_iff`,
  `Papers.arxiv_2105_07954.forall_isBlockIdempotent_eq_one_of_mulEquiv`,
  `Papers.arxiv_2105_07954.principalBlockIdempotent_centralizer_eq_one_of_eq_one`,
  `Papers.arxiv_2105_07954.isBlockIdempotent_centralizer_eq_one_of_unique_block`.
* `Papers.arxiv_2105_07954.brauerRestrict_ne_zero_of_normal_isPGroup`,
  `Papers.arxiv_2105_07954.isBlockIdempotent_eq_one_of_normal_isPGroup_centralizer_le`,
  `Papers.arxiv_2105_07954.principalBlockIdempotent_eq_one_of_normal_isPGroup_centralizer_le`.
* `Papers.arxiv_2105_07954.centralIdempotentsProdOrderIso`,
  `Papers.arxiv_2105_07954.blockIdempotentProdEquiv`,
  `Papers.arxiv_2105_07954.natCard_isBlockIdempotent_eq_card_conjClasses`,
  `Papers.arxiv_2105_07954.natCard_isBlockIdempotent_prod_eq_card_conjClasses`,
  `Papers.arxiv_2105_07954.natCard_isBlockIdempotent_prod_eq_card_irreducibleCharacters`,
  `Papers.arxiv_2105_07954.subsingleton_of_unique_block_prod`.
* `Papers.arxiv_2105_07954.unique_block_perm_fin_three_and_prod_card_witness`.

## Source correspondence

* `main.tex` (lines 200–208, 225):
  `Papers.arxiv_2105_07954.principalBlockIdempotent_eq_one_iff_forall_isBlockIdempotent`,
  `Papers.arxiv_2105_07954.natCard_isBlockIdempotent_eq_one_iff`,
  `Papers.arxiv_2105_07954.forall_isBlockIdempotent_eq_one_of_mulEquiv`,
  `Papers.arxiv_2105_07954.principalBlockIdempotent_centralizer_eq_one_of_eq_one`,
  `Papers.arxiv_2105_07954.isBlockIdempotent_centralizer_eq_one_of_unique_block`.
* `main.tex` (lines 220–221, `[LiBookII, Corollary 6.2.9]`):
  `Papers.arxiv_2105_07954.brauerRestrict_ne_zero_of_normal_isPGroup`,
  `Papers.arxiv_2105_07954.isBlockIdempotent_eq_one_of_normal_isPGroup_centralizer_le`,
  `Papers.arxiv_2105_07954.principalBlockIdempotent_eq_one_of_normal_isPGroup_centralizer_le`.
* `main.tex` (lines 234–236):
  `Papers.arxiv_2105_07954.centralIdempotentsProdOrderIso`,
  `Papers.arxiv_2105_07954.blockIdempotentProdEquiv`,
  `Papers.arxiv_2105_07954.natCard_isBlockIdempotent_eq_card_conjClasses`,
  `Papers.arxiv_2105_07954.natCard_isBlockIdempotent_prod_eq_card_conjClasses`,
  `Papers.arxiv_2105_07954.natCard_isBlockIdempotent_prod_eq_card_irreducibleCharacters`,
  `Papers.arxiv_2105_07954.subsingleton_of_unique_block_prod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_07954

open scoped MonoidAlgebra

/-! ### 1. Unique-Block Characterizations and Brauer's Third Main Theorem Inheritance -/

section UniqueBlockTransport

/-- Transporting the unique-block property across a group isomorphism `e : G ≃* G'`. -/
theorem forall_isBlockIdempotent_eq_one_of_mulEquiv {F G G' : Type*} [CommRing F] [Group G]
    [Group G'] (e : G ≃* G') (hG : ∀ b : F[G], Ring.IsBlockIdempotent b → b = 1) :
    ∀ b' : F[G'], Ring.IsBlockIdempotent b' → b' = 1 := by
  let σ : F[G] ≃+* F[G'] := (MonoidAlgebra.domCongr F F e).toRingEquiv
  intro b' hb'
  have hsymm : σ.symm b' = 1 := hG (σ.symm b') (hb'.map σ.symm)
  calc b' = σ (σ.symm b') := (σ.apply_symm_apply b').symm
    _ = σ 1 := by rw [hsymm]
    _ = 1 := map_one σ

end UniqueBlockTransport

section UniqueBlockFiniteGroup

variable {F G : Type*} [Field F] [Group G] [Finite G]

/-- Over a field `F` and finite group `G`, the principal block idempotent of `F[G]` equals `1` if
and only if `1` is the unique block idempotent of `F[G]`. -/
theorem principalBlockIdempotent_eq_one_iff_forall_isBlockIdempotent :
    MonoidAlgebra.principalBlockIdempotent F G = 1 ↔
      ∀ b : F[G], Ring.IsBlockIdempotent b → b = 1 := by
  refine ⟨fun h1 b hb ↦ ?_,
    fun hall ↦ hall _ (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent F G)⟩
  have h1_block : Ring.IsBlockIdempotent (1 : F[G]) :=
    h1 ▸ MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent F G
  have hcases := h1_block.mul_eq_zero_or_eq hb.mem_centralIdempotents
  rw [mul_one] at hcases
  exact hcases.resolve_left hb.ne_zero

/-- Over a field `F` and finite group `G`, `F[G]` has cardinality `1` of block idempotents if and
only if every block idempotent of `F[G]` equals `1`. -/
theorem natCard_isBlockIdempotent_eq_one_iff :
    Nat.card {b : F[G] // Ring.IsBlockIdempotent b} = 1 ↔
      ∀ b : F[G], Ring.IsBlockIdempotent b → b = 1 := by
  refine ⟨fun hcard ↦ ?_, fun hall ↦ ?_⟩
  · have : Fintype G := Fintype.ofFinite G
    have : Module.Finite F F[G] := .of_basis (MonoidAlgebra.basis G F)
    have : IsNoetherianRing F[G] := IsNoetherianRing.of_finite F F[G]
    obtain ⟨x₀, hx₀⟩ := Nat.card_eq_one_iff_exists.mp hcard
    obtain ⟨n, bi, hcomp, hblock⟩ :=
      Ring.exists_completeOrthogonalIdempotents_isBlockIdempotent F[G]
    obtain ⟨i₀, -, -⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (hcomp.complete.symm ▸ one_ne_zero)
    have hij : ∀ j : Fin n, j = i₀ := fun j ↦
      hcomp.injective_of_isBlockIdempotent hblock <|
        congrArg Subtype.val ((hx₀ ⟨bi j, hblock j⟩).trans (hx₀ ⟨bi i₀, hblock i₀⟩).symm)
    have hbi_one : bi i₀ = 1 := by
      rw [← hcomp.complete, Finset.sum_eq_single i₀ (fun j _ hjne ↦ (hjne (hij j)).elim)
        (fun hnot ↦ (hnot (Finset.mem_univ i₀)).elim)]
    intro b hb
    calc b = (x₀ : F[G]) := congrArg Subtype.val (hx₀ ⟨b, hb⟩)
      _ = bi i₀ := congrArg Subtype.val (hx₀ ⟨bi i₀, hblock i₀⟩).symm
      _ = 1 := hbi_one
  · have h1 : Ring.IsBlockIdempotent (1 : F[G]) :=
      principalBlockIdempotent_eq_one_iff_forall_isBlockIdempotent.mpr hall ▸
        MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent F G
    exact Nat.card_eq_one_iff_exists.mpr ⟨⟨1, h1⟩, fun ⟨b, hb⟩ ↦ Subtype.ext (hall b hb)⟩

end UniqueBlockFiniteGroup

section UniqueBlockCentralizer

variable {p : ℕ} [Fact p.Prime] {F G : Type*} [Field F] [CharP F p] [Group G] [Finite G]

/-- By Brauer's Third Main Theorem, if `MonoidAlgebra.principalBlockIdempotent F G = 1`, then
`MonoidAlgebra.principalBlockIdempotent F C_G(Q) = 1` for every `p`-subgroup `Q ≤ G`. -/
theorem principalBlockIdempotent_centralizer_eq_one_of_eq_one
    (hG : MonoidAlgebra.principalBlockIdempotent F G = 1) (Q : Subgroup G) (hQ : IsPGroup p Q) :
    MonoidAlgebra.principalBlockIdempotent F (Subgroup.centralizer (Q : Set G)) = 1 := by
  rw [← MonoidAlgebra.brauerRestrict_principalBlockIdempotent Q hQ, hG,
    MonoidAlgebra.brauerRestrict_one]

/-- If `F[G]` has a unique block over a field `F` of prime characteristic `p` and `Q ≤ G` is a
`p`-subgroup, then `F[C_G(Q)]` also has a unique block. -/
theorem isBlockIdempotent_centralizer_eq_one_of_unique_block
    (hG : ∀ b : F[G], Ring.IsBlockIdempotent b → b = 1) (Q : Subgroup G) (hQ : IsPGroup p Q)
    {e : F[Subgroup.centralizer (Q : Set G)]} (he : Ring.IsBlockIdempotent e) :
    e = 1 :=
  principalBlockIdempotent_eq_one_iff_forall_isBlockIdempotent.mp
    (principalBlockIdempotent_centralizer_eq_one_of_eq_one
      (principalBlockIdempotent_eq_one_iff_forall_isBlockIdempotent.mpr hG) Q hQ)
    e he

end UniqueBlockCentralizer

/-! ### 2. Self-Centralizing Normal $p$-Subgroup Unique-Block Theorem -/

section NormalPSubgroupUniqueBlock

/-- In any ring `R`, if `c` is a nonzero idempotent, the left ideal generated by `1 - c` is
proper, so there exists a simple cyclic quotient `R ⧸ 𝔪` containing a nonzero element fixed by
`c`. -/
private lemma exists_simple_quotient_fixed_of_isIdempotentElem {R : Type*} [Ring R] {c : R}
    (hc : IsIdempotentElem c) (hc0 : c ≠ 0) :
    ∃ (𝔪 : Ideal R) (_ : IsSimpleModule R (R ⧸ 𝔪)) (v : R ⧸ 𝔪), v ≠ 0 ∧ c • v = v := by
  have hne_top : (Ideal.span {1 - c} : Ideal R) ≠ ⊤ := fun htop ↦ hc0 <| by
    have hle : (Ideal.span {(1 : R)} : Ideal R) ≤ Ideal.span {1 - c} := by
      rw [Ideal.span_singleton_one, htop]
    have hmul := (IsIdempotentElem.span_singleton_le_iff_mul_eq hc.one_sub).mp hle
    rw [one_mul] at hmul
    exact sub_eq_self.mp hmul
  obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span {1 - c}) hne_top
  have hsimp : IsSimpleModule R (R ⧸ 𝔪) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪_max)
  let v : R ⧸ 𝔪 := Submodule.Quotient.mk (1 : R)
  have hv_ne : v ≠ 0 := fun hv0 ↦
    h𝔪_max.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr ((Submodule.Quotient.mk_eq_zero 𝔪).mp hv0))
  have h1c_mem : 1 - c ∈ 𝔪 := hle (Ideal.mem_span_singleton_self (1 - c))
  have hcv : c • v = v := by
    have hsub : (1 - c) • v = 0 := by
      change Submodule.Quotient.mk ((1 - c) * 1) = 0
      rw [mul_one, Submodule.Quotient.mk_eq_zero]
      exact h1c_mem
    rw [sub_smul, one_smul, sub_eq_zero] at hsub
    exact hsub.symm
  exact ⟨𝔪, hsimp, v, hv_ne, hcv⟩

variable {p : ℕ} [Fact p.Prime] {F G : Type*} [Field F] [CharP F p] [Group G] [Finite G]

/-- For a normal `p`-subgroup `N ◁ G` in characteristic `p`, no nonzero central idempotent `c` of
`F[G]` is annihilated by `MonoidAlgebra.brauerRestrict F N`. -/
private lemma eq_zero_of_brauerRestrict_eq_zero_of_normal_isPGroup (N : Subgroup G) [N.Normal]
    (hN : IsPGroup p N) {c : F[G]} (hc : c ∈ TauCeti.centralIdempotents F[G])
    (h0 : MonoidAlgebra.brauerRestrict F N c = 0) :
    c = 0 := by
  classical
  by_contra hc0
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨𝔪, hsimp, v, hv_ne, hcv⟩ := exists_simple_quotient_fixed_of_isIdempotentElem
    (TauCeti.isIdempotentElem_of_mem_centralIdempotents hc) hc0
  have : IsSimpleModule F[G] (F[G] ⧸ 𝔪) := hsimp
  obtain ⟨ℓ, hℓv⟩ := Module.Projective.exists_dual_eq_one F hv_ne
  have hN_ker := MonoidAlgebra.normal_isPGroup_le_ker_ofModule (F := F) hN (F[G] ⧸ 𝔪)
  have hN_act : ∀ ⦃x : G⦄, x ∈ N → ∀ m : F[G] ⧸ 𝔪, MonoidAlgebra.single x (1 : F) • m = m :=
    fun _ hx ↦ Representation.mem_ker_ofModule_iff.mp (hN_ker hx)
  have hconj_v : ∀ (n : N) (g : G),
      MonoidAlgebra.single (n.1 * g * n.1⁻¹) (1 : F) • v =
        MonoidAlgebra.single g (1 : F) • v := fun n g ↦ by
    have hmul : MonoidAlgebra.single (n.1 * g * n.1⁻¹) (1 : F) =
        MonoidAlgebra.single n.1 (1 : F) * MonoidAlgebra.single g (1 : F) *
          MonoidAlgebra.single n.1⁻¹ (1 : F) := by
      simp [MonoidAlgebra.single_mul_single]
    rw [hmul, mul_smul, mul_smul, hN_act (N.inv_mem n.2) v, hN_act n.2 _]
  have hc_cent : c ∈ Subalgebra.center F F[G] :=
    Subalgebra.mem_center_iff.mpr
      (Subring.mem_center_iff.mp (TauCeti.mem_centralIdempotents.mp hc).2)
  let _ : MulAction N G := MulAction.compHom G (Subgroup.conjAction N)
  let f : G → F := fun g ↦ c.coeff g * ℓ (MonoidAlgebra.single g (1 : F) • v)
  have hf_inv : ∀ (n : N) (g : G), f (n • g) = f g := fun n g ↦ by
    change c.coeff (n.1 * g * n.1⁻¹) * ℓ (MonoidAlgebra.single (n.1 * g * n.1⁻¹) (1 : F) • v) =
      c.coeff g * ℓ (MonoidAlgebra.single g (1 : F) • v)
    rw [MonoidAlgebra.coeff_conj_eq_of_mem_center hc_cent n.1 g, hconj_v n g]
  have hc_sum : c = ∑ g : G, c.coeff g • MonoidAlgebra.single g (1 : F) := by
    ext g
    simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
  have hsum_eq_one : ∑ g : G, f g = 1 := by
    calc ∑ g : G, f g
        = ∑ g : G, ℓ ((c.coeff g • MonoidAlgebra.single g (1 : F)) • v) := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [smul_assoc, ℓ.map_smul, smul_eq_mul]
      _ = ℓ ((∑ g : G, c.coeff g • MonoidAlgebra.single g (1 : F)) • v) := by
            rw [Finset.sum_smul, map_sum]
      _ = ℓ (c • v) := by rw [← hc_sum]
      _ = 1 := by rw [hcv, hℓv]
  rw [hN.sum_eq_sum_fixed_of_charP hf_inv] at hsum_eq_one
  have hsum_zero :
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ ∀ n : N, n • g = g), f g = 0 := by
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    have hfix : g ∈ MulAut.fixedSubgroup (Subgroup.conjAction N) :=
      (Finset.mem_filter.mp hg).2
    rw [Subgroup.fixedSubgroup_conjAction] at hfix
    have hcoeff0 : c.coeff g = 0 := by
      have hbr :=
        congrArg (fun w : F[Subgroup.centralizer (N : Set G)] ↦ w.coeff ⟨g, hfix⟩) h0
      simpa only [MonoidAlgebra.brauerRestrict_coeff, MonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] using hbr
    simp [f, hcoeff0]
  exact one_ne_zero (hsum_eq_one.symm.trans hsum_zero)

/-- For a normal `p`-subgroup `N ◁ G` and any block idempotent `b` of `F[G]` over a field `F` of
characteristic `p`, `MonoidAlgebra.brauerRestrict F N b ≠ 0`. -/
theorem brauerRestrict_ne_zero_of_normal_isPGroup (N : Subgroup G) [N.Normal] (hN : IsPGroup p N)
    {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    MonoidAlgebra.brauerRestrict F N b ≠ 0 :=
  fun h0 ↦ hb.ne_zero
    (eq_zero_of_brauerRestrict_eq_zero_of_normal_isPGroup N hN hb.mem_centralIdempotents h0)

/-- If `N ◁ G` is a normal `p`-subgroup with `C_G(N) ≤ N`, then `1` is the unique block idempotent
of `F[G]` over any field `F` of characteristic `p`. -/
theorem isBlockIdempotent_eq_one_of_normal_isPGroup_centralizer_le (N : Subgroup G) [N.Normal]
    (hN : IsPGroup p N) (hC : Subgroup.centralizer (N : Set G) ≤ N) {b : F[G]}
    (hb : Ring.IsBlockIdempotent b) :
    b = 1 := by
  have hCp : IsPGroup p (Subgroup.centralizer (N : Set G)) :=
    hN.of_injective (Subgroup.inclusion hC) (Subgroup.inclusion_injective hC)
  have hbr_mem : MonoidAlgebra.brauerRestrict F N b ∈
      TauCeti.centralIdempotents F[Subgroup.centralizer (N : Set G)] :=
    MonoidAlgebra.brauerRestrict_mem_centralIdempotents hN hb.mem_centralIdempotents
  rw [MonoidAlgebra.centralIdempotents_eq_pair_of_isPGroup p hCp, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hbr_mem
  have hbr_one : MonoidAlgebra.brauerRestrict F N b = 1 :=
    hbr_mem.resolve_left (brauerRestrict_ne_zero_of_normal_isPGroup N hN hb)
  have hbr_sub : MonoidAlgebra.brauerRestrict F N (1 - b) = 0 := by
    rw [MonoidAlgebra.brauerRestrict_sub, MonoidAlgebra.brauerRestrict_one, hbr_one, sub_self]
  have hsub0 : 1 - b = 0 := eq_zero_of_brauerRestrict_eq_zero_of_normal_isPGroup N hN
    (TauCeti.one_sub_mem_centralIdempotents hb.mem_centralIdempotents) hbr_sub
  exact (sub_eq_zero.mp hsub0).symm

/-- If `N ◁ G` is a normal `p`-subgroup with `C_G(N) ≤ N`, then the principal block idempotent of
`F[G]` equals `1` over any field `F` of characteristic `p`. -/
theorem principalBlockIdempotent_eq_one_of_normal_isPGroup_centralizer_le (N : Subgroup G)
    [N.Normal] (hN : IsPGroup p N) (hC : Subgroup.centralizer (N : Set G) ≤ N) :
    MonoidAlgebra.principalBlockIdempotent F G = 1 :=
  isBlockIdempotent_eq_one_of_normal_isPGroup_centralizer_le N hN hC
    (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent F G)

end NormalPSubgroupUniqueBlock

/-! ### 3. Block Count of $k[R \times A]$ and Triviality of the $p'$-Factor -/

section DirectProductCentralMaps

variable {F R A : Type*} [CommRing F] [Monoid R] [Monoid A]

private lemma mapDomainAlgHom_snd_comp_inr :
    (MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.snd R A)).comp
      (MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.inr R A)) = AlgHom.id F F[A] := by
  apply AlgHom.toLinearMap_injective
  ext a
  simp

private lemma mapDomainAlgHom_snd_inr (x : F[A]) :
    MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.snd R A)
      (MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.inr R A) x) = x :=
  AlgHom.congr_fun (mapDomainAlgHom_snd_comp_inr (F := F) (R := R) (A := A)) x

private lemma mapDomainAlgHom_inr_mem_centralIdempotents {e : F[A]}
    (he : e ∈ TauCeti.centralIdempotents F[A]) :
    MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.inr R A) e ∈
      TauCeti.centralIdempotents F[R × A] := by
  let ι : F[A] →ₐ[F] F[R × A] := MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.inr R A)
  have hcomm_inl : ∀ (r : R) (x : F[A]),
      MonoidAlgebra.single (r, (1 : A)) (1 : F) * ι x =
        ι x * MonoidAlgebra.single (r, (1 : A)) (1 : F) := fun r x ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]
    | single a t => simp [ι, MonoidAlgebra.single_mul_single]
  refine TauCeti.mem_centralIdempotents.mpr
    ⟨(TauCeti.isIdempotentElem_of_mem_centralIdempotents he).map ι,
      Subring.mem_center_iff.mpr fun y ↦ ?_⟩
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [add_mul, mul_add, hu, hv]
  | single ra s =>
    have hra : MonoidAlgebra.single ra s =
        MonoidAlgebra.single (ra.1, (1 : A)) (1 : F) * ι (MonoidAlgebra.single ra.2 s) := by
      simp [ι, MonoidAlgebra.single_mul_single]
    rw [hra, mul_assoc, ← map_mul, (TauCeti.mul_comm_of_mem_centralIdempotents he _).symm,
      map_mul, ← mul_assoc, hcomm_inl ra.1 e, mul_assoc]

private lemma mapDomainAlgHom_snd_mem_centralIdempotents {c : F[R × A]}
    (hc : c ∈ TauCeti.centralIdempotents F[R × A]) :
    MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.snd R A) c ∈
      TauCeti.centralIdempotents F[A] := by
  let π : F[R × A] →ₐ[F] F[A] := MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.snd R A)
  refine TauCeti.mem_centralIdempotents.mpr
    ⟨(TauCeti.isIdempotentElem_of_mem_centralIdempotents hc).map π,
      Subring.mem_center_iff.mpr fun y ↦ ?_⟩
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [add_mul, mul_add, hu, hv]
  | single a s =>
    have hsa : MonoidAlgebra.single a s = π (MonoidAlgebra.single ((1 : R), a) s) := by
      simp [π]
    rw [hsa, ← map_mul, ← map_mul, TauCeti.mul_comm_of_mem_centralIdempotents hc]

end DirectProductCentralMaps

section DirectProductBlocks

variable {p : ℕ} [Fact p.Prime] {F R A : Type*} [Field F] [CharP F p] [Group R] [Finite R]
  [Group A]

private lemma eq_zero_of_mapDomainAlgHom_snd_eq_zero (hR : IsPGroup p R) {d : F[R × A]}
    (hd : d ∈ TauCeti.centralIdempotents F[R × A])
    (hπ : MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.snd R A) d = 0) :
    d = 0 := by
  by_contra hd0
  obtain ⟨𝔪, hsimp, v, hv_ne, hdv⟩ := exists_simple_quotient_fixed_of_isIdempotentElem
    (TauCeti.isIdempotentElem_of_mem_centralIdempotents hd) hd0
  have : IsSimpleModule F[R × A] (F[R × A] ⧸ 𝔪) := hsimp
  let N : Subgroup (R × A) := (MonoidHom.snd R A).ker
  let eN : R ≃* N :=
    { toFun := fun r ↦ ⟨(r, 1), rfl⟩
      invFun := fun n ↦ n.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun n ↦ Subtype.ext (Prod.ext rfl n.2.symm)
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (mul_one 1).symm) }
  have : Finite N := Finite.of_equiv R eN.toEquiv
  have hNp : IsPGroup p N := hR.of_surjective eN.toMonoidHom eN.surjective
  have hN_ker := MonoidAlgebra.normal_isPGroup_le_ker_ofModule (F := F) hNp (F[R × A] ⧸ 𝔪)
  have hinl_act : ∀ (r : R) (m : F[R × A] ⧸ 𝔪),
      MonoidAlgebra.single (r, (1 : A)) (1 : F) • m = m := fun r m ↦
    Representation.mem_ker_ofModule_iff.mp (hN_ker (show (r, (1 : A)) ∈ N from rfl)) m
  let ι : F[A] →ₐ[F] F[R × A] := MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.inr R A)
  let π : F[R × A] →ₐ[F] F[A] := MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.snd R A)
  have hact_eq : ∀ (x : F[R × A]) (m : F[R × A] ⧸ 𝔪), x • m = (ι (π x)) • m := fun x m ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [add_smul, map_add, map_add, add_smul, hu, hv]
    | single ra s =>
      have hra : MonoidAlgebra.single ra s =
          MonoidAlgebra.single (ra.1, (1 : A)) (1 : F) *
            MonoidAlgebra.single ((1 : R), ra.2) s := by
        simp [MonoidAlgebra.single_mul_single]
      have hιπ : ι (π (MonoidAlgebra.single ra s)) = MonoidAlgebra.single ((1 : R), ra.2) s := by
        simp [ι, π]
      rw [hιπ, hra, mul_smul, hinl_act]
  have hv0 : v = 0 := by
    calc v = d • v := hdv.symm
      _ = (ι (π d)) • v := hact_eq d v
      _ = 0 := by rw [hπ, map_zero, zero_smul]
  exact hv_ne hv0

private lemma mapDomainAlgHom_inr_snd_of_mem_centralIdempotents (hR : IsPGroup p R)
    {c : F[R × A]} (hc : c ∈ TauCeti.centralIdempotents F[R × A]) :
    MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.inr R A)
        (MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.snd R A) c) = c := by
  let ι : F[A] →ₐ[F] F[R × A] := MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.inr R A)
  let π : F[R × A] →ₐ[F] F[A] := MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.snd R A)
  have hπc : π c ∈ TauCeti.centralIdempotents F[A] := mapDomainAlgHom_snd_mem_centralIdempotents hc
  have hc' : ι (π c) ∈ TauCeti.centralIdempotents F[R × A] :=
    mapDomainAlgHom_inr_mem_centralIdempotents hπc
  have hπ_comp : π (ι (π c)) = π c := mapDomainAlgHom_snd_inr (R := R) (π c)
  have hπc_idem : π c * (1 - π c) = 0 :=
    (TauCeti.isIdempotentElem_of_mem_centralIdempotents hπc).mul_one_sub_self
  have hd₁ : c * (1 - ι (π c)) = 0 :=
    eq_zero_of_mapDomainAlgHom_snd_eq_zero hR
      (TauCeti.mul_mem_centralIdempotents hc (TauCeti.one_sub_mem_centralIdempotents hc'))
      (by rw [map_mul, map_sub, map_one, hπ_comp, hπc_idem])
  have hd₂ : ι (π c) * (1 - c) = 0 :=
    eq_zero_of_mapDomainAlgHom_snd_eq_zero hR
      (TauCeti.mul_mem_centralIdempotents hc' (TauCeti.one_sub_mem_centralIdempotents hc))
      (by rw [map_mul, map_sub, map_one, hπ_comp, hπc_idem])
  rw [mul_sub, mul_one, sub_eq_zero] at hd₁ hd₂
  exact hd₂.trans ((TauCeti.mul_comm_of_mem_centralIdempotents hc (ι (π c))).symm.trans hd₁.symm)

/-- Order isomorphism `TauCeti.centralIdempotents F[A] ≃o TauCeti.centralIdempotents F[R × A]`
induced by `MonoidHom.inr R A` and `MonoidHom.snd R A` for a finite `p`-group `R` over a field `F`
of prime characteristic `p`. -/
noncomputable def centralIdempotentsProdOrderIso (hR : IsPGroup p R) :
    TauCeti.centralIdempotents F[A] ≃o TauCeti.centralIdempotents F[R × A] where
  toFun e := ⟨MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.inr R A) e.1,
    mapDomainAlgHom_inr_mem_centralIdempotents e.2⟩
  invFun c := ⟨MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.snd R A) c.1,
    mapDomainAlgHom_snd_mem_centralIdempotents c.2⟩
  left_inv e := Subtype.ext <| mapDomainAlgHom_snd_inr (R := R) e.1
  right_inv c := Subtype.ext <| mapDomainAlgHom_inr_snd_of_mem_centralIdempotents hR c.2
  map_rel_iff' {e₁ e₂} := by
    rw [TauCeti.centralIdempotents_le_iff, TauCeti.centralIdempotents_le_iff]
    change MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.inr R A) e₁.1 *
        MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.inr R A) e₂.1 =
        MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.inr R A) e₁.1 ↔
      (e₁ : F[A]) * (e₂ : F[A]) = (e₁ : F[A])
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [← map_mul, h]⟩
    have hπ := congrArg (MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.snd R A)) h
    rw [map_mul, mapDomainAlgHom_snd_inr, mapDomainAlgHom_snd_inr] at hπ
    exact hπ

/-- Underlying group-algebra element of `centralIdempotentsProdOrderIso hR e`. -/
@[simp, grind =]
theorem coe_centralIdempotentsProdOrderIso_apply (hR : IsPGroup p R)
    (e : TauCeti.centralIdempotents F[A]) :
    (centralIdempotentsProdOrderIso hR e : F[R × A]) =
      MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.inr R A) e.1 := by
  rfl

/-- Underlying group-algebra element of `(centralIdempotentsProdOrderIso hR).symm c`. -/
@[simp, grind =]
theorem coe_centralIdempotentsProdOrderIso_symm_apply (hR : IsPGroup p R)
    (c : TauCeti.centralIdempotents F[R × A]) :
    ((centralIdempotentsProdOrderIso hR).symm c : F[A]) =
      MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.snd R A) c.1 := by
  rfl

/-- Bijection `{b : F[R × A] // Ring.IsBlockIdempotent b} ≃ {e : F[A] // Ring.IsBlockIdempotent e}`
induced by projection `R × A →* A` and inclusion `A →* R × A` when `R` is a finite `p`-group and
`F` has prime characteristic `p`. -/
noncomputable def blockIdempotentProdEquiv (hR : IsPGroup p R) :
    {b : F[R × A] // Ring.IsBlockIdempotent b} ≃ {e : F[A] // Ring.IsBlockIdempotent e} where
  toFun b :=
    let iso := centralIdempotentsProdOrderIso (F := F) (A := A) hR
    let cb : TauCeti.centralIdempotents F[R × A] := ⟨b.1, b.2.mem_centralIdempotents⟩
    ⟨(iso.symm cb : F[A]), Ring.isBlockIdempotent_iff_exists_isAtom.mpr
      ⟨(iso.symm cb).2, (iso.symm.isAtom_iff cb).mpr
        (Ring.isBlockIdempotent_iff_exists_isAtom.mp b.2).2⟩⟩
  invFun e :=
    let iso := centralIdempotentsProdOrderIso (F := F) (A := A) hR
    let ce : TauCeti.centralIdempotents F[A] := ⟨e.1, e.2.mem_centralIdempotents⟩
    ⟨(iso ce : F[R × A]), Ring.isBlockIdempotent_iff_exists_isAtom.mpr
      ⟨(iso ce).2, (iso.isAtom_iff ce).mpr
        (Ring.isBlockIdempotent_iff_exists_isAtom.mp e.2).2⟩⟩
  left_inv b := by
    apply Subtype.ext
    exact mapDomainAlgHom_inr_snd_of_mem_centralIdempotents hR b.2.mem_centralIdempotents
  right_inv e := by
    apply Subtype.ext
    exact mapDomainAlgHom_snd_inr (R := R) e.1

/-- Underlying group-algebra element of `blockIdempotentProdEquiv hR b`. -/
@[simp, grind =]
theorem coe_blockIdempotentProdEquiv_apply (hR : IsPGroup p R)
    (b : {b : F[R × A] // Ring.IsBlockIdempotent b}) :
    (blockIdempotentProdEquiv hR b : F[A]) =
      MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.snd R A) b.1 := by
  rfl

/-- Underlying group-algebra element of `(blockIdempotentProdEquiv hR).symm e`. -/
@[simp, grind =]
theorem coe_blockIdempotentProdEquiv_symm_apply (hR : IsPGroup p R)
    (e : {e : F[A] // Ring.IsBlockIdempotent e}) :
    ((blockIdempotentProdEquiv hR).symm e : F[R × A]) =
      MonoidAlgebra.mapDomainAlgHom F F (MonoidHom.inr R A) e.1 := by
  rfl

end DirectProductBlocks

section CoprimeGroupBlockCount

variable {p : ℕ} {k A : Type*} [Field k] [CharP k p] [IsAlgClosed k] [Group A] [Finite A]

/-- Over an algebraically closed field `k` of characteristic `p`, the number of block idempotents
of `k[A]` for a finite group `A` with `¬ p ∣ Nat.card A` equals `Nat.card (ConjClasses A)`. -/
theorem natCard_isBlockIdempotent_eq_card_conjClasses (hA : ¬ p ∣ Nat.card A) :
    Nat.card {e : k[A] // Ring.IsBlockIdempotent e} = Nat.card (ConjClasses A) := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype (ConjClasses A) := Fintype.ofFinite (ConjClasses A)
  have hA_ne : (Nat.card A : k) ≠ 0 := mt (CharP.cast_eq_zero_iff k p (Nat.card A)).mp hA
  have hA_unit : IsUnit (Nat.card A : k) := hA_ne.isUnit
  let _ : Invertible (Nat.card A : k) := hA_unit.invertible
  have : NeZero (Nat.card A : k) := ⟨hA_ne⟩
  have : Module.Finite k k[A] := .of_basis (MonoidAlgebra.basis A k)
  obtain ⟨d, fam, hfam_irr, hfam_ind, -⟩ := TauCeti.exists_irreducible_family_conjClasses k A
  have := hfam_irr
  let bi : ConjClasses A → k[A] := fun C ↦ TauCeti.Representation.splitCentralIdempotent (fam C)
  have hblock : ∀ C : ConjClasses A, Ring.IsBlockIdempotent (bi C) :=
    fun C ↦ TauCeti.Representation.isBlockIdempotent_splitCentralIdempotent hA_unit (fam C)
  have hbi_eq : bi = fun C ↦ TauCeti.Representation.primitiveCentralIdempotent (fam C) :=
    funext fun C ↦ TauCeti.Representation.splitCentralIdempotent_eq_primitiveCentralIdempotent
      (fam C)
  have hcomp : CompleteOrthogonalIdempotents bi :=
    hbi_eq ▸ TauCeti.Representation.completeOrthogonalIdempotents_primitiveCentralIdempotent
      fam hfam_ind rfl
  have hinj : Function.Injective bi := hcomp.injective_of_isBlockIdempotent hblock
  have hrange : {e : k[A] | Ring.IsBlockIdempotent e} = Set.range bi :=
    hcomp.setOf_isBlockIdempotent_eq_range hblock
  refine (Nat.card_congr (Equiv.ofBijective (fun C ↦ ⟨bi C, hblock C⟩) ⟨?_, ?_⟩)).symm
  · intro C₁ C₂ hEq
    exact hinj (congrArg Subtype.val hEq)
  · rintro ⟨e, he⟩
    have he_mem : e ∈ {x : k[A] | Ring.IsBlockIdempotent x} := he
    rw [hrange] at he_mem
    obtain ⟨C, rfl⟩ := he_mem
    exact ⟨C, rfl⟩

end CoprimeGroupBlockCount

section CoprimeDirectProductBlockCount

variable {p : ℕ} [Fact p.Prime] {k R A : Type*} [Field k] [CharP k p] [IsAlgClosed k]
  [Group R] [Finite R] [Group A] [Finite A]

/-- Over an algebraically closed field `k` of prime characteristic `p`, if `R` is a finite
`p`-group and `A` is a finite `p'`-group (`¬ p ∣ Nat.card A`), the number of block idempotents of
`k[R × A]` equals `Nat.card (ConjClasses A)`. -/
theorem natCard_isBlockIdempotent_prod_eq_card_conjClasses (hR : IsPGroup p R)
    (hA : ¬ p ∣ Nat.card A) :
    Nat.card {b : k[R × A] // Ring.IsBlockIdempotent b} = Nat.card (ConjClasses A) :=
  (Nat.card_congr (blockIdempotentProdEquiv (F := k) (A := A) hR)).trans
    (natCard_isBlockIdempotent_eq_card_conjClasses (k := k) hA)

/-- Over an algebraically closed field `k` of prime characteristic `p`, if `R` is a finite
`p`-group and `A` is a finite `p'`-group (`¬ p ∣ Nat.card A`), then `k[R × A]` has as many block
idempotents as `A` has ordinary irreducible characters over any algebraically closed field `K` of
characteristic zero. -/
theorem natCard_isBlockIdempotent_prod_eq_card_irreducibleCharacters {K : Type*} [Field K]
    [CharZero K] [IsAlgClosed K] (hR : IsPGroup p R) (hA : ¬ p ∣ Nat.card A) :
    Nat.card {b : k[R × A] // Ring.IsBlockIdempotent b} =
      Nat.card (TauCeti.irreducibleCharacters K A) := by
  let _ : Invertible (Nat.card A : K) := (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit.invertible
  exact (natCard_isBlockIdempotent_prod_eq_card_conjClasses (k := k) hR hA).trans
    (TauCeti.card_irreducibleCharacters K A).symm

/-- Over an algebraically closed field `k` of prime characteristic `p`, if `R` is a finite
`p`-group, `A` is a finite `p'`-group (`¬ p ∣ Nat.card A`), and `k[R × A]` has a unique block, then
`A` is trivial (`Subsingleton A`). -/
theorem subsingleton_of_unique_block_prod (hR : IsPGroup p R) (hA : ¬ p ∣ Nat.card A)
    (huniq : ∀ b : k[R × A], Ring.IsBlockIdempotent b → b = 1) :
    Subsingleton A := by
  have hcard1 : Nat.card (ConjClasses A) = 1 :=
    (natCard_isBlockIdempotent_prod_eq_card_conjClasses (k := k) hR hA).symm.trans
      ((natCard_isBlockIdempotent_eq_one_iff (F := k) (G := R × A)).mpr huniq)
  obtain ⟨c₀, hc₀⟩ := Nat.card_eq_one_iff_exists.mp hcard1
  have ha1 : ∀ a : A, a = 1 := fun a ↦ by
    obtain ⟨g, hg⟩ := isConj_iff.mp <| ConjClasses.mk_eq_mk_iff_isConj.mp <|
      (hc₀ (ConjClasses.mk (1 : A))).trans (hc₀ (ConjClasses.mk a)).symm
    simpa using hg.symm
  exact ⟨fun a b ↦ (ha1 a).trans (ha1 b).symm⟩

end CoprimeDirectProductBlockCount

/-! ### 4. Concrete Non-Vacuity and Sharpness Witness -/

section ConcreteWitness

/-- Non-vacuity and sharpness witness at `p = 3`:
1. In `Equiv.Perm (Fin 3)`, `N = alternatingGroup (Fin 3)` is a normal `3`-subgroup satisfying
   `C_G(N) ≤ N`, so `(ZMod 3)[Equiv.Perm (Fin 3)]` has `1` as its unique block idempotent.
2. For `R = Multiplicative (ZMod 3)` and `A = Multiplicative (ZMod 2)` over
   `AlgebraicClosure (ZMod 3)`, the direct-product group algebra has `2` block idempotents, so the
   unique-block hypothesis in `subsingleton_of_unique_block_prod` cannot be dropped. -/
theorem unique_block_perm_fin_three_and_prod_card_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      IsPGroup 3 (alternatingGroup (Fin 3)) ∧
      Subgroup.centralizer
        ((alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) ≤
        alternatingGroup (Fin 3) ∧
      (∀ b : (ZMod 3)[Equiv.Perm (Fin 3)], Ring.IsBlockIdempotent b → b = 1) ∧
      Nat.card
        {b : (AlgebraicClosure (ZMod 3))[Multiplicative (ZMod 3) × Multiplicative (ZMod 2)] //
          Ring.IsBlockIdempotent b} = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    have h2 : 2 * Fintype.card (alternatingGroup (Fin 3)) = Fintype.card (Equiv.Perm (Fin 3)) :=
      two_mul_card_alternatingGroup
    rw [Fintype.card_perm, Fintype.card_fin] at h2
    change 2 * Fintype.card (alternatingGroup (Fin 3)) = 6 at h2
    rw [Nat.card_eq_fintype_card]
    omega
  have hA3_p : IsPGroup 3 (alternatingGroup (Fin 3)) :=
    IsPGroup.iff_card.mpr ⟨1, by simpa using hcardA3⟩
  have hC_le : Subgroup.centralizer
      ((alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) ≤
      alternatingGroup (Fin 3) := by
    have hτ : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈ alternatingGroup (Fin 3) :=
      Equiv.Perm.mem_alternatingGroup.mpr (by decide)
    have hcheck : ∀ σ : Equiv.Perm (Fin 3),
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * σ =
          σ * (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) →
        Equiv.Perm.sign σ = 1 := by decide
    exact fun σ hσ ↦ Equiv.Perm.mem_alternatingGroup.mpr
      (hcheck σ (Subgroup.mem_centralizer_iff.mp hσ _ hτ))
  have : CharP (AlgebraicClosure (ZMod 3)) 3 :=
    charP_of_injective_algebraMap
      (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))).injective 3
  have hR : IsPGroup 3 (Multiplicative (ZMod 3)) :=
    IsPGroup.of_card (n := 1) <| by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, pow_one]
  have hA : ¬ 3 ∣ Nat.card (Multiplicative (ZMod 2)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    decide
  have hconj2 : Nat.card (ConjClasses (Multiplicative (ZMod 2))) = 2 := by
    have hbij : Function.Bijective (ConjClasses.mk : Multiplicative (ZMod 2) → _) :=
      ⟨fun x y hxy ↦ by
        obtain ⟨c, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy)
        rw [mul_right_comm, mul_inv_cancel, one_mul],
       Quotient.exists_rep⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
  refine ⟨inferInstance, hA3_p, hC_le,
    fun b hb ↦ isBlockIdempotent_eq_one_of_normal_isPGroup_centralizer_le
      (alternatingGroup (Fin 3)) hA3_p hC_le hb, ?_⟩
  rw [natCard_isBlockIdempotent_prod_eq_card_conjClasses hR hA, hconj2]

end ConcreteWitness

end Papers.arxiv_2105_07954

end
