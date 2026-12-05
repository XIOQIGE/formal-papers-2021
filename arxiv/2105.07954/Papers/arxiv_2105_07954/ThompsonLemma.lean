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

public import Papers.arxiv_2105_07954.SemidirectSetup
public import Papers.arxiv_2105_07954.UniqueBlock

/-!
# A Block-Theoretic Proof of Thompson's $A \times B$-Lemma

This module completes the formalization under standard Lean axioms of Radha Kessar and Markus
Linckelmann's block-theoretic proof of Thompson's $A \times B$-Lemma (`arXiv:2105.07954v1`):

Given a finite $p$-group $P$, a $p'$-group $A$, a $p$-group $B$, and an injective group
homomorphism $\iota : A \times B \to \mathrm{Aut}(P)$ such that $A$ acts trivially on $C_P(B)$,
form the finite semidirect product $G = P \rtimes_\iota (A \times B)$ and its subgroups
$S = P \rtimes B$ and $Q = C_P(B) \times B$:

1. Since $S$ is a normal $p$-subgroup of $G$ satisfying $C_G(S) \le S$, the modular group algebra
   $F[G]$ over any field $F$ of characteristic $p$ has a unique block (`b = 1`).
2. Since $Q \le S$ is a $p$-subgroup of $G$, Brauer's Third Main Theorem implies that $F[C_G(Q)]$
   also has a unique block.
3. Because $A$ centralizes $C_P(B)$ and $Q$ is self-centralizing in $S$ ($C_S(Q) \le Q$), the
   centralizer $C_G(Q)$ decomposes as a direct product $C_S(Q) \times A$ with $C_S(Q)$ a finite
   $p$-group. Over an algebraically closed field $k$ of characteristic $p$, $k[C_G(Q)]$ therefore
   has as many blocks as $A$ has ordinary irreducible characters (and conjugacy classes), forcing
   $A$ to be trivial (`Subsingleton A`, and `A = ⊥` for commuting subgroups
   $A, B \le \mathrm{Aut}(P)$).
4. Concrete witnesses on $P = \mathrm{Multiplicative}(\mathrm{ZMod}\;3 \times \mathrm{ZMod}\;3)$ at
   $p = 3$ verify non-degenerate inhabitation of the hypotheses (`|P| = 9`, `B ≠ ⊥`,
   `1 < |C_P(B)| < |P|`) as well as sharpness of both the centralizer-triviality hypothesis on
   $C_P(B)$ and the coprimality hypothesis $p \nmid |A|$.

## Main declarations (in `Papers.arxiv_2105_07954`)

* `isBlockIdempotent_semidirect_eq_one`, `principalBlockIdempotent_semidirect_eq_one`,
  `isBlockIdempotent_centralizerProdSubgroup_eq_one`,
  `natCard_isBlockIdempotent_centralizerProdSubgroup_eq_card_irreducibleCharacters`: unique block
  of $F[P \rtimes_\iota (A \times B)]$, unique block of $F[C_G(Q)]$, and equality of the block
  count of $k[C_G(Q)]$ with $|\mathrm{Irr}_K(A)|$.
* `thompson_a_prod_b_lemma`: Thompson's $A \times B$-Lemma for an injective action
  $\iota : A \times B \to* \mathrm{MulAut}\;P$.
* `thompson_a_mul_b_lemma`: Thompson's $A \times B$-Lemma for commuting subgroups
  $A, B \le \mathrm{MulAut}\;P$.
* `thompson_nondegenerate_zmod3_witness`, `exists_nontrivial_coprime_aut_not_fixing_centralizer`,
  `exists_nontrivial_p_aut_fixing_centralizer`: non-degenerate domain inhabitation and
  hypothesis-sharpness witnesses at $p = 3$.

## Source correspondence

* `main.tex` (`arXiv:2105.07954v1`, lines 220–221, $kG$ has a unique
  block): `isBlockIdempotent_semidirect_eq_one`, `principalBlockIdempotent_semidirect_eq_one`.
* `main.tex` (`arXiv:2105.07954v1`, line 225, $kC_G(Q)$ has a unique
  block): `isBlockIdempotent_centralizerProdSubgroup_eq_one`.
* `main.tex` (`arXiv:2105.07954v1`, lines 234–235, $kC_G(Q)$ has
  $|\mathrm{Irr}(A)|$ blocks):
  `natCard_isBlockIdempotent_centralizerProdSubgroup_eq_card_irreducibleCharacters`.
* `main.tex` (`arXiv:2105.07954v1`, lines 211–214 and 216–236,
  Theorem — Thompson's $A \times B$-Lemma): `thompson_a_prod_b_lemma`, `thompson_a_mul_b_lemma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_07954

open scoped MonoidAlgebra

/-! ### 1. Intermediate Block-Theoretic Lemmas on $G = P \rtimes_\iota (A \times B)$ -/

section SemidirectBlocks

/-- Bijection on block idempotent subtypes induced by a group isomorphism `e : G₁ ≃* G₂`. -/
private noncomputable def blockIdempotentCongrOfMulEquiv (F : Type*) [CommRing F]
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    {b : F[G₁] // Ring.IsBlockIdempotent b} ≃ {b : F[G₂] // Ring.IsBlockIdempotent b} :=
  let σ : F[G₁] ≃+* F[G₂] := (MonoidAlgebra.domCongr F F e).toRingEquiv
  { toFun := fun b ↦ ⟨σ b.1, b.2.map σ⟩
    invFun := fun b ↦ ⟨σ.symm b.1, b.2.map σ.symm⟩
    left_inv := fun b ↦ Subtype.ext (σ.symm_apply_apply b.1)
    right_inv := fun b ↦ Subtype.ext (σ.apply_symm_apply b.1) }

variable {p : ℕ} [Fact p.Prime]

/-- For a finite `p`-group `P`, a `p`-group `B`, and an injective action
`ι : A × B →* MulAut P` with `¬ p ∣ Nat.card A`, `1` is the unique block idempotent of
`F[P ⋊[ι] (A × B)]` over any field `F` of characteristic `p`. -/
theorem isBlockIdempotent_semidirect_eq_one {F P A B : Type*} [Field F] [CharP F p]
    [Group P] [Finite P] [Group A] [Group B] (hP : IsPGroup p P)
    {ι : A × B →* MulAut P} (hι : Function.Injective ι) (hA : ¬ p ∣ Nat.card A)
    (hB : IsPGroup p B) {b : F[P ⋊[ι] (A × B)]} (hb : Ring.IsBlockIdempotent b) :
    b = 1 := by
  have : Finite (P ⋊[ι] (A × B)) := finite_semidirectProduct_of_mulAut_injective hι
  exact isBlockIdempotent_eq_one_of_normal_isPGroup_centralizer_le (sylowSubgroup ι)
    (isPGroup_sylowSubgroup hP hB ι) (centralizer_sylowSubgroup_le hP hι hA) hb

/-- Principal-block form of `isBlockIdempotent_semidirect_eq_one`: the principal block idempotent
of `F[P ⋊[ι] (A × B)]` equals `1`. -/
theorem principalBlockIdempotent_semidirect_eq_one {F P A B : Type*} [Field F] [CharP F p]
    [Group P] [Finite P] [Group A] [Group B] (hP : IsPGroup p P)
    {ι : A × B →* MulAut P} (hι : Function.Injective ι) (hA : ¬ p ∣ Nat.card A)
    (hB : IsPGroup p B) :
    @MonoidAlgebra.principalBlockIdempotent F (P ⋊[ι] (A × B)) _ _
      (finite_semidirectProduct_of_mulAut_injective hι) = 1 := by
  have : Finite (P ⋊[ι] (A × B)) := finite_semidirectProduct_of_mulAut_injective hι
  exact principalBlockIdempotent_eq_one_of_normal_isPGroup_centralizer_le (sylowSubgroup ι)
    (isPGroup_sylowSubgroup hP hB ι) (centralizer_sylowSubgroup_le hP hι hA)

/-- By Brauer's Third Main Theorem applied to the `p`-subgroup `Q = centralizerProdSubgroup ι` of
`G = P ⋊[ι] (A × B)`, `1` is the unique block idempotent of `F[C_G(Q)]` over any field `F` of
characteristic `p`. -/
theorem isBlockIdempotent_centralizerProdSubgroup_eq_one {F P A B : Type*} [Field F] [CharP F p]
    [Group P] [Finite P] [Group A] [Group B] (hP : IsPGroup p P)
    {ι : A × B →* MulAut P} (hι : Function.Injective ι) (hA : ¬ p ∣ Nat.card A)
    (hB : IsPGroup p B)
    {e : F[Subgroup.centralizer (centralizerProdSubgroup ι : Set (P ⋊[ι] (A × B)))]}
    (he : Ring.IsBlockIdempotent e) :
    e = 1 := by
  have : Finite (P ⋊[ι] (A × B)) := finite_semidirectProduct_of_mulAut_injective hι
  exact isBlockIdempotent_centralizer_eq_one_of_unique_block
    (fun _ hb ↦ isBlockIdempotent_semidirect_eq_one hP hι hA hB hb)
    (centralizerProdSubgroup ι) (isPGroup_centralizerProdSubgroup hP hB ι) he

/-- Over an algebraically closed field `k` of characteristic `p` and an algebraically closed field
`K` of characteristic zero, when `A` acts trivially on `C_P(B)`, the group algebra `k[C_G(Q)]` of
the centralizer of `Q = C_P(B) × B` in `G = P ⋊[ι] (A × B)` has as many block idempotents as `A`
has ordinary irreducible characters over `K`. -/
theorem natCard_isBlockIdempotent_centralizerProdSubgroup_eq_card_irreducibleCharacters
    {k K P A B : Type*} [Field k] [CharP k p] [IsAlgClosed k] [Field K] [CharZero K]
    [IsAlgClosed K] [Group P] [Finite P] [Group A] [Group B] (hP : IsPGroup p P)
    {ι : A × B →* MulAut P} (hι : Function.Injective ι) (hA : ¬ p ∣ Nat.card A)
    (hB : IsPGroup p B)
    (htriv : ∀ (a : A) (x : P), (∀ b : B, ι (1, b) x = x) → ι (a, 1) x = x) :
    Nat.card
      {b : k[Subgroup.centralizer (centralizerProdSubgroup ι : Set (P ⋊[ι] (A × B)))] //
        Ring.IsBlockIdempotent b} =
      Nat.card (TauCeti.irreducibleCharacters K A) := by
  have : Finite (P ⋊[ι] (A × B)) := finite_semidirectProduct_of_mulAut_injective hι
  have : Finite A := finite_left_of_mulAut_prod_injective hι
  exact (Nat.card_congr (blockIdempotentCongrOfMulEquiv k (centralizerQMulEquiv htriv))).trans
    (natCard_isBlockIdempotent_prod_eq_card_irreducibleCharacters (k := k) (K := K)
      (isPGroup_sylowSubgroup_inf_centralizer hP hB ι) hA)

end SemidirectBlocks

/-! ### 2. Main Theorem: Thompson's $A \times B$-Lemma -/

section MainTheorem

/-- **Thompson's $A \times B$-Lemma** (direct-product action form): if `P` is a finite `p`-group,
`ι : A × B →* MulAut P` is an injective group homomorphism with `¬ p ∣ Nat.card A` and `B` a
`p`-group, and `A` fixes pointwise every element of `P` fixed by `B`, then `A` is trivial
(`Subsingleton A`). -/
theorem thompson_a_prod_b_lemma {p : ℕ} [Fact p.Prime] {P A B : Type*}
    [Group P] [Finite P] [Group A] [Group B] (hP : IsPGroup p P)
    {ι : A × B →* MulAut P} (hι : Function.Injective ι)
    (hA : ¬ p ∣ Nat.card A) (hB : IsPGroup p B)
    (htriv : ∀ (a : A) (x : P), (∀ b : B, ι (1, b) x = x) → ι (a, 1) x = x) :
    Subsingleton A := by
  let k := AlgebraicClosure (ZMod p)
  have : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  have : Finite A := finite_left_of_mulAut_prod_injective hι
  have : Finite (P ⋊[ι] (A × B)) := finite_semidirectProduct_of_mulAut_injective hι
  have huniq_cent :
      ∀ e : k[Subgroup.centralizer (centralizerProdSubgroup ι : Set (P ⋊[ι] (A × B)))],
        Ring.IsBlockIdempotent e → e = 1 :=
    fun _ he ↦ isBlockIdempotent_centralizerProdSubgroup_eq_one hP hι hA hB he
  have huniq_prod :=
    forall_isBlockIdempotent_eq_one_of_mulEquiv (centralizerQMulEquiv htriv) huniq_cent
  exact subsingleton_of_unique_block_prod (k := k)
    (isPGroup_sylowSubgroup_inf_centralizer hP hB ι) hA huniq_prod

/-- **Thompson's $A \times B$-Lemma** (commuting automorphism subgroups form): let `P` be a finite
`p`-group and let `A, B ≤ MulAut P` be elementwise commuting subgroups with `¬ p ∣ Nat.card A` and
`B` a `p`-group. If every `a ∈ A` fixes every element of `P` fixed pointwise by `B`, then
`A = ⊥`. -/
theorem thompson_a_mul_b_lemma {p : ℕ} [Fact p.Prime] {P : Type*}
    [Group P] [Finite P] (hP : IsPGroup p P)
    {A B : Subgroup (MulAut P)} (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    (hA : ¬ p ∣ Nat.card A) (hB : IsPGroup p B)
    (htriv : ∀ a ∈ A, ∀ x : P, (∀ b ∈ B, b x = x) → a x = x) :
    A = ⊥ := by
  let ι : A × B →* MulAut P := prodMulAutHom hcomm
  have hι : Function.Injective ι := prodMulAutHom_injective hcomm hA hB
  have htriv' : ∀ (a : A) (x : P), (∀ b : B, ι (1, b) x = x) → ι (a, 1) x = x := by
    intro a x hfix
    have hB_fix : ∀ b ∈ B, b x = x := fun b hb ↦ by simpa [ι] using hfix ⟨b, hb⟩
    simpa [ι] using htriv a.1 a.2 x hB_fix
  have : Subsingleton A := thompson_a_prod_b_lemma hP hι hA hB htriv'
  rw [eq_bot_iff]
  intro a ha
  exact congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : A) 1)

end MainTheorem

/-! ### 3. Non-Degenerate Domain Inhabitation and Hypothesis-Sharpness Witnesses -/

section SharpnessAndInhabitation

private lemma natCard_zmod3_prod : Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]

private lemma isPGroup_zmod3_prod : IsPGroup 3 (Multiplicative (ZMod 3 × ZMod 3)) :=
  IsPGroup.of_card (n := 2) (by rw [natCard_zmod3_prod]; decide)

private lemma shearAutZMod3_ofAdd (x y : ZMod 3) :
    shearAutZMod3 (Multiplicative.ofAdd (x, y)) = Multiplicative.ofAdd (x + y, y) :=
  Multiplicative.toAdd.injective (by simp)

private lemma shearAutZMod3_ne_one : shearAutZMod3 ≠ 1 := by
  intro h
  have heval := congrArg (fun φ : MulAut (Multiplicative (ZMod 3 × ZMod 3)) ↦
    (Multiplicative.toAdd (φ (Multiplicative.ofAdd (0, 1)))).1) h
  simp only [toAdd_shearAutZMod3_apply, zero_add, MulAut.one_apply, toAdd_ofAdd] at heval
  exact one_ne_zero heval

private lemma shearAutZMod3_pow_three : shearAutZMod3 ^ 3 = 1 := by
  refine MulEquiv.ext fun v ↦ ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
  rw [pow_three, MulAut.mul_apply, MulAut.mul_apply, shearAutZMod3_ofAdd,
    shearAutZMod3_ofAdd, shearAutZMod3_ofAdd, MulAut.one_apply]
  congr 1
  ext
  · have h3 : (3 : ZMod 3) = 0 := by decide
    calc x + y + y + y = x + (3 : ZMod 3) * y := by ring
      _ = x := by rw [h3, zero_mul, add_zero]
  · rfl

private lemma natCard_shearSubgroupZMod3 : Nat.card shearSubgroupZMod3 = 3 := by
  have hdvd : orderOf shearAutZMod3 ∣ 3 := orderOf_dvd_of_pow_eq_one shearAutZMod3_pow_three
  have hord : orderOf shearAutZMod3 = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left
      (fun h1 ↦ shearAutZMod3_ne_one (orderOf_eq_one_iff.mp h1))
  rw [shearSubgroupZMod3_def, Nat.card_zpowers, hord]

private lemma isPGroup_three_shearSubgroupZMod3 : IsPGroup 3 shearSubgroupZMod3 :=
  IsPGroup.of_card (n := 1) (by rw [natCard_shearSubgroupZMod3, pow_one])

private lemma shearSubgroupZMod3_ne_bot : shearSubgroupZMod3 ≠ ⊥ := by
  intro hbot
  have hmem : shearAutZMod3 ∈ shearSubgroupZMod3 :=
    mem_shearSubgroupZMod3_iff.mpr (Subgroup.mem_zpowers shearAutZMod3)
  rw [hbot, Subgroup.mem_bot] at hmem
  exact shearAutZMod3_ne_one hmem

private lemma forall_mem_shearSubgroupZMod3_fix_iff (x y : ZMod 3) :
    (∀ b ∈ shearSubgroupZMod3,
      b (Multiplicative.ofAdd (x, y)) = Multiplicative.ofAdd (x, y)) ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun hy ↦ ?_⟩
  · have h1 := h shearAutZMod3
      (mem_shearSubgroupZMod3_iff.mpr (Subgroup.mem_zpowers shearAutZMod3))
    rw [shearAutZMod3_ofAdd] at h1
    have hfst := congrArg (fun u ↦ (Multiplicative.toAdd u).1) h1
    simpa only [toAdd_ofAdd, add_eq_left] using hfst
  · subst hy
    have hle : shearSubgroupZMod3 ≤
        MulAction.stabilizer (MulAut (Multiplicative (ZMod 3 × ZMod 3)))
          (Multiplicative.ofAdd (x, (0 : ZMod 3))) := by
      rw [shearSubgroupZMod3_def, Subgroup.zpowers_le, MulAction.mem_stabilizer_iff,
        MulAut.smul_def, shearAutZMod3_ofAdd, add_zero]
    exact fun b hb ↦ hle hb

private lemma natCard_fixed_shearSubgroupZMod3 :
    Nat.card {x : Multiplicative (ZMod 3 × ZMod 3) | ∀ b ∈ shearSubgroupZMod3, b x = x} = 3 := by
  let e : ZMod 3 ≃ {x : Multiplicative (ZMod 3 × ZMod 3) | ∀ b ∈ shearSubgroupZMod3, b x = x} :=
    { toFun := fun c ↦ ⟨Multiplicative.ofAdd (c, 0),
        (forall_mem_shearSubgroupZMod3_fix_iff c 0).mpr rfl⟩
      invFun := fun u ↦ (Multiplicative.toAdd u.1).1
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ by
        apply Subtype.ext
        obtain ⟨⟨x, y⟩, hx⟩ := Multiplicative.ofAdd.surjective u.1
        have hy0 : y = 0 := (forall_mem_shearSubgroupZMod3_fix_iff x y).mp (hx ▸ u.2)
        change Multiplicative.ofAdd ((Multiplicative.toAdd u.1).1, 0) = u.1
        rw [← hx, hy0]
        simp }
  rw [← Nat.card_congr e, Nat.card_zmod]

/-- Non-degenerate domain inhabitation witness for `thompson_a_mul_b_lemma` on
`P = Multiplicative (ZMod 3 × ZMod 3)` at `p = 3` with `B = shearSubgroupZMod3`: `|P| = 9`, `P` and
`B` are `3`-groups with `B ≠ ⊥`, the fixed-point set `C_P(B)` satisfies `1 < |C_P(B)| < |P|`, the
hypotheses on `A` are satisfiable, and every subgroup `A ≤ MulAut P` satisfying them equals `⊥`. -/
theorem thompson_nondegenerate_zmod3_witness :
    Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 ∧
      IsPGroup 3 (Multiplicative (ZMod 3 × ZMod 3)) ∧
      IsPGroup 3 shearSubgroupZMod3 ∧
      shearSubgroupZMod3 ≠ ⊥ ∧
      1 < Nat.card {x : Multiplicative (ZMod 3 × ZMod 3) | ∀ b ∈ shearSubgroupZMod3, b x = x} ∧
      Nat.card {x : Multiplicative (ZMod 3 × ZMod 3) | ∀ b ∈ shearSubgroupZMod3, b x = x} <
        Nat.card (Multiplicative (ZMod 3 × ZMod 3)) ∧
      (∃ A : Subgroup (MulAut (Multiplicative (ZMod 3 × ZMod 3))),
        (∀ a ∈ A, ∀ b ∈ shearSubgroupZMod3, Commute a b) ∧
        ¬ 3 ∣ Nat.card A ∧
        (∀ a ∈ A, ∀ x : Multiplicative (ZMod 3 × ZMod 3),
          (∀ b ∈ shearSubgroupZMod3, b x = x) → a x = x)) ∧
      (∀ A : Subgroup (MulAut (Multiplicative (ZMod 3 × ZMod 3))),
        (∀ a ∈ A, ∀ b ∈ shearSubgroupZMod3, Commute a b) →
        ¬ 3 ∣ Nat.card A →
        (∀ a ∈ A, ∀ x : Multiplicative (ZMod 3 × ZMod 3),
          (∀ b ∈ shearSubgroupZMod3, b x = x) → a x = x) →
        A = ⊥) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨natCard_zmod3_prod, isPGroup_zmod3_prod, isPGroup_three_shearSubgroupZMod3,
    shearSubgroupZMod3_ne_bot,
    by rw [natCard_fixed_shearSubgroupZMod3]; decide,
    by rw [natCard_fixed_shearSubgroupZMod3, natCard_zmod3_prod]; decide,
    ⟨⊥, comm_bot_shearSubgroupZMod3, by rw [Subgroup.card_bot]; decide, ?_⟩,
    fun A hcomm hA htriv ↦
      thompson_a_mul_b_lemma isPGroup_zmod3_prod hcomm hA isPGroup_three_shearSubgroupZMod3 htriv⟩
  rintro a ha x -
  rw [Subgroup.mem_bot.mp ha, MulAut.one_apply]

/-- Sharpness of the `C_P(B)`-centralization hypothesis `htriv` in `thompson_a_mul_b_lemma`: on
`P = Multiplicative (ZMod 3 × ZMod 3)` at `p = 3`, the order-`2` inversion automorphism
`(x, y) ↦ (-x, -y)` generates a `3'`-subgroup `A ≤ MulAut P` commuting elementwise with the
`3`-subgroup `B = shearSubgroupZMod3` yet satisfying `A ≠ ⊥`. -/
theorem exists_nontrivial_coprime_aut_not_fixing_centralizer :
    ∃ A : Subgroup (MulAut (Multiplicative (ZMod 3 × ZMod 3))),
      (∀ a ∈ A, ∀ b ∈ shearSubgroupZMod3, Commute a b) ∧
      ¬ 3 ∣ Nat.card A ∧
      IsPGroup 3 shearSubgroupZMod3 ∧
      A ≠ ⊥ ∧
      ¬ (∀ a ∈ A, ∀ x : Multiplicative (ZMod 3 × ZMod 3),
          (∀ b ∈ shearSubgroupZMod3, b x = x) → a x = x) := by
  let τ : MulAut (Multiplicative (ZMod 3 × ZMod 3)) :=
    MulEquiv.inv (Multiplicative (ZMod 3 × ZMod 3))
  let A : Subgroup (MulAut (Multiplicative (ZMod 3 × ZMod 3))) := Subgroup.zpowers τ
  have hτ_ne : τ ≠ 1 := by
    intro h1
    have heval := congrArg (fun φ : MulAut (Multiplicative (ZMod 3 × ZMod 3)) ↦
      (Multiplicative.toAdd (φ (Multiplicative.ofAdd (1, 0)))).1) h1
    change (-1 : ZMod 3) = (1 : ZMod 3) at heval
    exact (by decide : (-1 : ZMod 3) ≠ 1) heval
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hτ_sq : τ ^ 2 = 1 := MulEquiv.ext fun v ↦ inv_inv v
  have hcardA : Nat.card A = 2 := by
    have hdvd : orderOf τ ∣ 2 := orderOf_dvd_of_pow_eq_one hτ_sq
    have hord : orderOf τ = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left
        (fun h1 ↦ hτ_ne (orderOf_eq_one_iff.mp h1))
    rw [Nat.card_zpowers, hord]
  have hcomm_τ : ∀ b : MulAut (Multiplicative (ZMod 3 × ZMod 3)), Commute τ b :=
    fun b ↦ MulEquiv.ext fun v ↦ (map_inv b v).symm
  have hcomm : ∀ a ∈ A, ∀ b ∈ shearSubgroupZMod3, Commute a b := by
    intro a ha b _
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    exact (hcomm_τ b).zpow_left k
  have hA_cop : ¬ 3 ∣ Nat.card A := by
    rw [hcardA]
    decide
  have hA_ne_bot : A ≠ ⊥ := by
    intro hbot
    have hmem : τ ∈ A := Subgroup.mem_zpowers τ
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hτ_ne hmem
  refine ⟨A, hcomm, hA_cop, isPGroup_three_shearSubgroupZMod3, hA_ne_bot, fun htriv ↦ hA_ne_bot ?_⟩
  exact thompson_a_mul_b_lemma isPGroup_zmod3_prod hcomm hA_cop
    isPGroup_three_shearSubgroupZMod3 htriv

/-- Sharpness of the coprimality hypothesis `¬ p ∣ Nat.card A` in `thompson_a_mul_b_lemma`: on
`P = Multiplicative (ZMod 3 × ZMod 3)` at `p = 3`, taking `A = shearSubgroupZMod3` and
`B = shearSubgroupZMod3` satisfies elementwise commutativity, `IsPGroup 3 B`, and pointwise
triviality of `A` on `C_P(B)`, yet `A ≠ ⊥` (`3 ∣ Nat.card A`). -/
theorem exists_nontrivial_p_aut_fixing_centralizer :
    ∃ A : Subgroup (MulAut (Multiplicative (ZMod 3 × ZMod 3))),
      (∀ a ∈ A, ∀ b ∈ shearSubgroupZMod3, Commute a b) ∧
      3 ∣ Nat.card A ∧
      IsPGroup 3 shearSubgroupZMod3 ∧
      (∀ a ∈ A, ∀ x : Multiplicative (ZMod 3 × ZMod 3),
        (∀ b ∈ shearSubgroupZMod3, b x = x) → a x = x) ∧
      A ≠ ⊥ := by
  refine ⟨shearSubgroupZMod3, ?_, ?_, isPGroup_three_shearSubgroupZMod3,
    fun a ha _ hx ↦ hx a ha, shearSubgroupZMod3_ne_bot⟩
  · intro a ha b hb
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (mem_shearSubgroupZMod3_iff.mp ha)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (mem_shearSubgroupZMod3_iff.mp hb)
    exact Commute.zpow_zpow_self shearAutZMod3 m n
  · rw [natCard_shearSubgroupZMod3]

end SharpnessAndInhabitation

end Papers.arxiv_2105_07954

end
