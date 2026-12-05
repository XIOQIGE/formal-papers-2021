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

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Sylow

/-!
# Semidirect Product Setup for Thompson's $A \times B$-Lemma

Given groups $P$, $A$, $B$ and a group homomorphism $\iota : A \times B \to \mathrm{Aut}(P)$, this
module constructs the ambient semidirect product $G = P \rtimes_\iota (A \times B)$ together with
its key subgroups used in the block-theoretic proof of Thompson's $A \times B$-lemma by Kessar and
Linckelmann (`arXiv:2105.07954v1`):

* the normal subgroup $S = P \rtimes B$ of elements with trivial $A$-component, which is the unique
  Sylow $p$-subgroup of $G$ when $P$ and $B$ are finite $p$-groups and $p \nmid |A|$;
* the $p'$-complement $A \le G$, its faithful conjugation action on $S$, and the inclusion
  $C_G(S) \le S$;
* the $B$-fixed subgroup $C_P(B) \le P$ and the direct-product subgroup $Q = C_P(B) \times B \le S$,
  satisfying $C_S(Q) \le Q$ ($Q$ is self-centralizing in $S$) and the direct-product decomposition
  $C_G(Q) \simeq C_S(Q) \times A$ whenever $A$ centralizes $C_P(B)$;
* the product homomorphism $A \times B \to \mathrm{Aut}(P)$ for commuting subgroups
  $A, B \le \mathrm{Aut}(P)$, which is injective when $B$ is a $p$-group and $p \nmid |A|$;
* a concrete non-vacuity witness on $(\mathbb{Z}/3\mathbb{Z})^2$ at $p = 3$ with a nontrivial shear
  automorphism of order $3$.

## Main declarations

* `Papers.arxiv_2105_07954.finite_prod_of_mulAut_injective`,
  `Papers.arxiv_2105_07954.finite_left_of_mulAut_prod_injective`,
  `Papers.arxiv_2105_07954.finite_right_of_mulAut_prod_injective`,
  `Papers.arxiv_2105_07954.finite_semidirectProduct_of_mulAut_injective`: finiteness transfer
  from `[Finite P]` and `Function.Injective ι`.
* `Papers.arxiv_2105_07954.sylowSubgroup`, `Papers.arxiv_2105_07954.sylowSubgroupMulEquiv`,
  `Papers.arxiv_2105_07954.natCard_sylowSubgroup`,
  `Papers.arxiv_2105_07954.index_sylowSubgroup`,
  `Papers.arxiv_2105_07954.isPGroup_sylowSubgroup`,
  `Papers.arxiv_2105_07954.not_dvd_index_sylowSubgroup`,
  `Papers.arxiv_2105_07954.eq_sylowSubgroup_of_sylow`: the normal subgroup $S = P \rtimes B \le G$
  and its characterization as the unique Sylow $p$-subgroup of $G$.
* `Papers.arxiv_2105_07954.coprimeSubgroup`,
  `Papers.arxiv_2105_07954.coprimeSubgroupMulEquiv`,
  `Papers.arxiv_2105_07954.autActionOnSylow`,
  `Papers.arxiv_2105_07954.autActionOnSylow_injective`,
  `Papers.arxiv_2105_07954.centralizer_sylowSubgroup_le`: the subgroup $A \le G$, faithful
  conjugation on $S$, and $C_G(S) \le S$.
* `Papers.arxiv_2105_07954.fixedByB`, `Papers.arxiv_2105_07954.centralizerProdSubgroup`,
  `Papers.arxiv_2105_07954.centralizerProdSubgroupMulEquiv`,
  `Papers.arxiv_2105_07954.coprimeSubgroup_le_centralizer`,
  `Papers.arxiv_2105_07954.sylowSubgroup_inf_centralizer_le`,
  `Papers.arxiv_2105_07954.centralizerQMulEquiv`,
  `Papers.arxiv_2105_07954.isPGroup_sylowSubgroup_inf_centralizer`: the subgroup
  $Q = C_P(B) \times B$, its self-centralizing property $C_S(Q) \le Q$, and
  $C_G(Q) \simeq C_S(Q) \times A$.
* `Papers.arxiv_2105_07954.prodMulAutHom`, `Papers.arxiv_2105_07954.prodMulAutHom_injective`:
  the canonical homomorphism $A \times B \to \mathrm{Aut}(P)$ for commuting subgroups
  $A, B \le \mathrm{Aut}(P)$.
* `Papers.arxiv_2105_07954.natCard_shearZMod3_lt`: concrete non-vacuity check on
  $\mathrm{Multiplicative}(\mathrm{ZMod}\;3 \times \mathrm{ZMod}\;3)$ at $p = 3$.

## Source correspondence

* `main.tex`, lines 211–236 (group-theoretic setup and structural
  lemmas inside the proof of Thompson's $A \times B$-lemma).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_07954

section General

variable {P A B : Type*} [Group P] [Group A] [Group B]

private lemma finite_mulAut [Finite P] : Finite (MulAut P) :=
  Finite.of_injective (fun e : MulAut P ↦ (e : P → P)) DFunLike.coe_injective

/-- If $A \times B$ embeds into $\mathrm{Aut}(P)$ for a finite group $P$, then $A \times B$ is
finite. -/
theorem finite_prod_of_mulAut_injective [Finite P] {ι : A × B →* MulAut P}
    (hι : Function.Injective ι) : Finite (A × B) :=
  have : Finite (MulAut P) := finite_mulAut
  Finite.of_injective ι hι

/-- If $A \times B$ embeds into $\mathrm{Aut}(P)$ for a finite group $P$, then $A$ is finite. -/
theorem finite_left_of_mulAut_prod_injective [Finite P] {ι : A × B →* MulAut P}
    (hι : Function.Injective ι) : Finite A :=
  have : Finite (A × B) := finite_prod_of_mulAut_injective hι
  Finite.of_injective (fun a : A ↦ (a, (1 : B))) fun _ _ h ↦ (Prod.mk.inj h).1

/-- If $A \times B$ embeds into $\mathrm{Aut}(P)$ for a finite group $P$, then $B$ is finite. -/
theorem finite_right_of_mulAut_prod_injective [Finite P] {ι : A × B →* MulAut P}
    (hι : Function.Injective ι) : Finite B :=
  have : Finite (A × B) := finite_prod_of_mulAut_injective hι
  Finite.of_injective (fun b : B ↦ ((1 : A), b)) fun _ _ h ↦ (Prod.mk.inj h).2

/-- If $A \times B$ embeds into $\mathrm{Aut}(P)$ for a finite group $P$, then the semidirect
product $P \rtimes_\iota (A \times B)$ is finite. -/
theorem finite_semidirectProduct_of_mulAut_injective [Finite P] {ι : A × B →* MulAut P}
    (hι : Function.Injective ι) : Finite (P ⋊[ι] (A × B)) :=
  have : Finite (A × B) := finite_prod_of_mulAut_injective hι
  Finite.of_equiv (P × (A × B)) SemidirectProduct.equivProd.symm

/-! ### The subgroup $S = P \rtimes B$ -/

/-- The subgroup $S = P \rtimes B$ inside $G = P \rtimes_\iota (A \times B)$, consisting of all
elements whose $A$-coordinate is trivial. -/
def sylowSubgroup (ι : A × B →* MulAut P) : Subgroup (P ⋊[ι] (A × B)) :=
  ((MonoidHom.fst A B).comp SemidirectProduct.rightHom).ker

/-- Explicit characterization of `sylowSubgroup` as the kernel of the projection to $A$. -/
theorem sylowSubgroup_def (ι : A × B →* MulAut P) :
    sylowSubgroup ι = ((MonoidHom.fst A B).comp SemidirectProduct.rightHom).ker := by
  rfl

/-- An element of $P \rtimes_\iota (A \times B)$ lies in `sylowSubgroup ι` if and only if its
$A$-coordinate is $1$. -/
@[simp]
theorem mem_sylowSubgroup_iff {ι : A × B →* MulAut P} {g : P ⋊[ι] (A × B)} :
    g ∈ sylowSubgroup ι ↔ g.right.1 = 1 := by
  rfl

/-- The subgroup $S = P \rtimes B$ is normal in $P \rtimes_\iota (A \times B)$ as the kernel of the
projection onto $A$. -/
instance instNormalSylowSubgroup (ι : A × B →* MulAut P) : (sylowSubgroup ι).Normal :=
  MonoidHom.normal_ker ((MonoidHom.fst A B).comp SemidirectProduct.rightHom)

/-- Explicit group isomorphism between `sylowSubgroup ι` and the semidirect product
$P \rtimes_{\iota \circ \mathrm{inr}} B$. -/
def sylowSubgroupMulEquiv (ι : A × B →* MulAut P) :
    sylowSubgroup ι ≃* P ⋊[ι.comp (MonoidHom.inr A B)] B where
  toFun g := ⟨g.1.left, g.1.right.2⟩
  invFun x := ⟨⟨x.left, (1, x.right)⟩, rfl⟩
  left_inv g := Subtype.ext <| SemidirectProduct.ext rfl (Prod.ext g.2.symm rfl)
  right_inv x := SemidirectProduct.ext rfl rfl
  map_mul' g₁ g₂ := by
    have hg₁ : ι g₁.1.right = ι (1, g₁.1.right.2) := congrArg ι (Prod.ext g₁.2 rfl)
    ext
    · change (g₁.1 * g₂.1).left = g₁.1.left * ι (1, g₁.1.right.2) g₂.1.left
      rw [SemidirectProduct.mul_left, hg₁]
    · rfl

/-- Left coordinate of `sylowSubgroupMulEquiv ι g`. -/
@[simp]
theorem sylowSubgroupMulEquiv_apply_left {ι : A × B →* MulAut P} (g : sylowSubgroup ι) :
    (sylowSubgroupMulEquiv ι g).left = g.1.left := by
  rfl

/-- Right coordinate of `sylowSubgroupMulEquiv ι g`. -/
@[simp]
theorem sylowSubgroupMulEquiv_apply_right {ι : A × B →* MulAut P} (g : sylowSubgroup ι) :
    (sylowSubgroupMulEquiv ι g).right = g.1.right.2 := by
  rfl

/-- Coordinate formula for `sylowSubgroupMulEquiv`. -/
theorem sylowSubgroupMulEquiv_apply {ι : A × B →* MulAut P} (g : sylowSubgroup ι) :
    sylowSubgroupMulEquiv ι g = ⟨g.1.left, g.1.right.2⟩ := by
  rfl

/-- Left coordinate of the inverse `(sylowSubgroupMulEquiv ι).symm x`. -/
@[simp]
theorem left_coe_sylowSubgroupMulEquiv_symm {ι : A × B →* MulAut P}
    (x : P ⋊[ι.comp (MonoidHom.inr A B)] B) :
    ((sylowSubgroupMulEquiv ι).symm x : P ⋊[ι] (A × B)).left = x.left := by
  rfl

/-- Right coordinate of the inverse `(sylowSubgroupMulEquiv ι).symm x`. -/
@[simp]
theorem right_coe_sylowSubgroupMulEquiv_symm {ι : A × B →* MulAut P}
    (x : P ⋊[ι.comp (MonoidHom.inr A B)] B) :
    ((sylowSubgroupMulEquiv ι).symm x : P ⋊[ι] (A × B)).right = (1, x.right) := by
  rfl

/-- Inverse coordinate formula for `sylowSubgroupMulEquiv`. -/
theorem coe_sylowSubgroupMulEquiv_symm_apply {ι : A × B →* MulAut P}
    (x : P ⋊[ι.comp (MonoidHom.inr A B)] B) :
    ((sylowSubgroupMulEquiv ι).symm x : P ⋊[ι] (A × B)) = ⟨x.left, (1, x.right)⟩ := by
  rfl

/-- The cardinality of $S = P \rtimes B$ equals $|P| \cdot |B|$. -/
theorem natCard_sylowSubgroup [Finite P] {ι : A × B →* MulAut P}
    (hι : Function.Injective ι) :
    Nat.card (sylowSubgroup ι) = Nat.card P * Nat.card B := by
  have : Finite B := finite_right_of_mulAut_prod_injective hι
  let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite B
  let e : sylowSubgroup ι ≃ P × B :=
    (sylowSubgroupMulEquiv ι).toEquiv.trans SemidirectProduct.equivProd
  let _ := Fintype.ofEquiv (P × B) e.symm
  simp only [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_prod]

/-- The index of $S = P \rtimes B$ in $G = P \rtimes_\iota (A \times B)$ equals $|A|$. -/
theorem index_sylowSubgroup [Finite P] {ι : A × B →* MulAut P}
    (hι : Function.Injective ι) :
    (sylowSubgroup ι).index = Nat.card A := by
  have : Finite B := finite_right_of_mulAut_prod_injective hι
  have hS_pos : 0 < Nat.card P * Nat.card B := mul_pos Nat.card_pos Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left hS_pos
  calc
    (Nat.card P * Nat.card B) * (sylowSubgroup ι).index
      = Nat.card (sylowSubgroup ι) * (sylowSubgroup ι).index := by
          rw [natCard_sylowSubgroup hι]
    _ = Nat.card (P ⋊[ι] (A × B)) := (sylowSubgroup ι).card_mul_index
    _ = Nat.card P * (Nat.card A * Nat.card B) := by
          rw [SemidirectProduct.card, Nat.card_prod]
    _ = (Nat.card P * Nat.card B) * Nat.card A := by ring

private lemma isPGroup_semidirect {N H : Type*} [Group N] [Group H] {p : ℕ}
    (hN : IsPGroup p N) (hH : IsPGroup p H) (φ : H →* MulAut N) :
    IsPGroup p (N ⋊[φ] H) := by
  intro x
  obtain ⟨k, hk⟩ := hH x.right
  have hright : (x ^ p ^ k).right = 1 := by
    rw [← SemidirectProduct.rightHom_eq_right, map_pow, SemidirectProduct.rightHom_eq_right, hk]
  have hx : x ^ p ^ k = SemidirectProduct.inl (x ^ p ^ k).left := by
    ext
    · rfl
    · exact hright
  obtain ⟨m, hm⟩ := hN (x ^ p ^ k).left
  refine ⟨k + m, ?_⟩
  rw [pow_add, pow_mul, hx, ← map_pow, hm, map_one]

/-- When $P$ and $B$ are $p$-groups, the subgroup $S = P \rtimes B$ is a $p$-group. -/
theorem isPGroup_sylowSubgroup {p : ℕ} (hP : IsPGroup p P) (hB : IsPGroup p B)
    (ι : A × B →* MulAut P) : IsPGroup p (sylowSubgroup ι) :=
  (isPGroup_semidirect hP hB (ι.comp (MonoidHom.inr A B))).of_equiv
    (sylowSubgroupMulEquiv ι).symm

/-- When $p \nmid |A|$, the index of $S = P \rtimes B$ in $G$ is not divisible by $p$. -/
theorem not_dvd_index_sylowSubgroup {p : ℕ} [Finite P] {ι : A × B →* MulAut P}
    (hι : Function.Injective ι) (hA : ¬ p ∣ Nat.card A) :
    ¬ p ∣ (sylowSubgroup ι).index := by
  rwa [index_sylowSubgroup hι]

/-- When $P$ and $B$ are $p$-groups and $p \nmid |A|$, $S = P \rtimes B$ is the unique Sylow
$p$-subgroup of $G = P \rtimes_\iota (A \times B)$. -/
theorem eq_sylowSubgroup_of_sylow {p : ℕ} [Fact p.Prime] [Finite P] (hP : IsPGroup p P)
    {ι : A × B →* MulAut P} (hι : Function.Injective ι) (hA : ¬ p ∣ Nat.card A)
    (hB : IsPGroup p B) (T : Sylow p (P ⋊[ι] (A × B))) :
    (T : Subgroup (P ⋊[ι] (A × B))) = sylowSubgroup ι := by
  let S₀ : Sylow p (P ⋊[ι] (A × B)) :=
    (isPGroup_sylowSubgroup hP hB ι).toSylow (not_dvd_index_sylowSubgroup hι hA)
  have hle : (S₀ : Subgroup (P ⋊[ι] (A × B))) ≤ (T : Subgroup (P ⋊[ι] (A × B))) :=
    (isPGroup_sylowSubgroup hP hB ι).le_sylow_of_normal T
  exact S₀.maximal_isPGroup.eq_of_ge T.isPGroup hle

/-! ### The $p'$-complement $A \le G$, faithful action on $S$, and $C_G(S) \le S$ -/

/-- The subgroup of $P \rtimes_\iota (A \times B)$ isomorphic to $A$, consisting of elements of the
form $\langle 1, (a, 1) \rangle$. -/
def coprimeSubgroup (ι : A × B →* MulAut P) : Subgroup (P ⋊[ι] (A × B)) where
  carrier := {g | g.left = 1 ∧ g.right.2 = 1}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {x y} hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  inv_mem' {x} hx := ⟨by simp [hx.1], by simp [hx.2]⟩

/-- Membership in `coprimeSubgroup ι` means trivial $P$- and $B$-coordinates. -/
@[simp]
theorem mem_coprimeSubgroup_iff {ι : A × B →* MulAut P} {g : P ⋊[ι] (A × B)} :
    g ∈ coprimeSubgroup ι ↔ g.left = 1 ∧ g.right.2 = 1 := by
  rfl

/-- Canonical group isomorphism $A \simeq \mathrm{coprimeSubgroup}\;\iota$ sending
$a \mapsto \langle 1, (a, 1) \rangle$. -/
def coprimeSubgroupMulEquiv (ι : A × B →* MulAut P) : A ≃* coprimeSubgroup ι where
  toFun a := ⟨SemidirectProduct.inr (a, 1), ⟨rfl, rfl⟩⟩
  invFun g := g.1.right.1
  left_inv _ := rfl
  right_inv g := by
    refine Subtype.ext (SemidirectProduct.ext g.2.1.symm ?_)
    exact Prod.ext rfl g.2.2.symm
  map_mul' a₁ a₂ := by
    ext <;> simp

/-- Forward coercion formula for `coprimeSubgroupMulEquiv`. -/
@[simp]
theorem coe_coprimeSubgroupMulEquiv_apply {ι : A × B →* MulAut P} (a : A) :
    (coprimeSubgroupMulEquiv ι a : P ⋊[ι] (A × B)) = SemidirectProduct.inr (a, 1) := by
  rfl

/-- Inverse formula for `coprimeSubgroupMulEquiv`. -/
@[simp]
theorem coprimeSubgroupMulEquiv_symm_apply {ι : A × B →* MulAut P} (g : coprimeSubgroup ι) :
    (coprimeSubgroupMulEquiv ι).symm g = g.1.right.1 := by
  rfl

/-- Conjugation action of $A$ on the normal subgroup $S = P \rtimes B$, sending $a \in A$ to
conjugation by $\langle 1, (a, 1) \rangle$. -/
def autActionOnSylow (ι : A × B →* MulAut P) : A →* MulAut (sylowSubgroup ι) :=
  MulAut.conjNormal.comp (SemidirectProduct.inr.comp (MonoidHom.inl A B))

/-- Explicit composition formula for `autActionOnSylow`. -/
theorem autActionOnSylow_def (ι : A × B →* MulAut P) :
    autActionOnSylow ι =
      MulAut.conjNormal.comp (SemidirectProduct.inr.comp (MonoidHom.inl A B)) := by
  rfl

/-- Evaluation of `autActionOnSylow ι` at $a \in A$. -/
@[simp]
theorem autActionOnSylow_apply {ι : A × B →* MulAut P} (a : A) :
    autActionOnSylow ι a = MulAut.conjNormal (SemidirectProduct.inr (a, 1)) := by
  rfl

/-- If $\iota : A \times B \to \mathrm{Aut}(P)$ is injective, then $A$ acts faithfully by
conjugation on $S = P \rtimes B$. -/
theorem autActionOnSylow_injective {ι : A × B →* MulAut P} (hι : Function.Injective ι) :
    Function.Injective (autActionOnSylow ι) := by
  intro a₁ a₂ h
  suffices ι (a₁, 1) = ι (a₂, 1) by
    exact (Prod.mk.inj (hι this)).1
  ext y
  have hy : SemidirectProduct.inl y ∈ sylowSubgroup ι := rfl
  have heval := congrArg (fun φ : MulAut (sylowSubgroup ι) ↦
    ((φ ⟨SemidirectProduct.inl y, hy⟩ : sylowSubgroup ι) : P ⋊[ι] (A × B)).left) h
  simpa [autActionOnSylow_apply, MulAut.conjNormal_val, SemidirectProduct.inl_aut] using heval

/-- When $P$ is a finite $p$-group, $\iota$ is injective, and $p \nmid |A|$, the centralizer of
$S = P \rtimes B$ in $G = P \rtimes_\iota (A \times B)$ is contained in $S$. -/
theorem centralizer_sylowSubgroup_le {p : ℕ} [Fact p.Prime] [Finite P] (hP : IsPGroup p P)
    {ι : A × B →* MulAut P} (hι : Function.Injective ι) (hA : ¬ p ∣ Nat.card A) :
    Subgroup.centralizer (sylowSubgroup ι : Set (P ⋊[ι] (A × B))) ≤ sylowSubgroup ι := by
  have : Finite A := finite_left_of_mulAut_prod_injective hι
  let _ := Fintype.ofFinite A
  intro g hg
  rw [Subgroup.mem_centralizer_iff] at hg
  have hconj : ι g.right = MulAut.conj g.left⁻¹ := by
    ext y
    have hy : SemidirectProduct.inl y ∈ sylowSubgroup ι := rfl
    have hcomm := congrArg SemidirectProduct.left (hg (SemidirectProduct.inl y) hy)
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      map_one, MulAut.one_apply] at hcomm
    rw [MulAut.conj_apply, inv_inv, mul_assoc]
    exact eq_inv_mul_of_mul_eq hcomm.symm
  obtain ⟨k, hk⟩ := hP g.left⁻¹
  have hpow_right : g.right ^ p ^ k = 1 := by
    apply hι
    rw [map_pow, hconj, ← map_pow, hk, map_one, map_one]
  have ha_pow : g.right.1 ^ p ^ k = 1 := by
    change (MonoidHom.fst A B) g.right ^ p ^ k = 1
    rw [← map_pow, hpow_right, map_one]
  have hdvd₁ : orderOf g.right.1 ∣ p ^ k := orderOf_dvd_of_pow_eq_one ha_pow
  have hdvd₂ : orderOf g.right.1 ∣ Nat.card A := by
    rw [Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  have hcop : (p ^ k).Coprime (Nat.card A) :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hA).pow_left k
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hdvd₁ hdvd₂)

/-! ### Subgroup $Q = C_P(B) \times B$ and $C_G(Q) \simeq C_S(Q) \times A$ -/

/-- The subgroup $C_P(B) \le P$ of elements fixed pointwise by every $b \in B$ under $\iota$. -/
def fixedByB (ι : A × B →* MulAut P) : Subgroup P where
  carrier := {x : P | ∀ b : B, ι (1, b) x = x}
  one_mem' b := map_one (ι (1, b))
  mul_mem' {x y} hx hy b := by rw [map_mul, hx b, hy b]
  inv_mem' {x} hx b := by rw [map_inv, hx b]

/-- Membership in `fixedByB ι` means pointwise invariance under $\iota(1, b)$ for all $b \in B$. -/
@[simp]
theorem mem_fixedByB_iff {ι : A × B →* MulAut P} {x : P} :
    x ∈ fixedByB ι ↔ ∀ b : B, ι (1, b) x = x := by
  rfl

/-- The subgroup $Q = C_P(B) \times B$ inside $G = P \rtimes_\iota (A \times B)$, consisting of
elements $\langle x, (1, b) \rangle$ with $x \in C_P(B)$. -/
def centralizerProdSubgroup (ι : A × B →* MulAut P) : Subgroup (P ⋊[ι] (A × B)) where
  carrier := {g | g.left ∈ fixedByB ι ∧ g.right.1 = 1}
  one_mem' := ⟨(fixedByB ι).one_mem, rfl⟩
  mul_mem' {x y} hx hy := by
    refine ⟨fun b ↦ ?_, by simp [hx.2, hy.2]⟩
    have hx_right : ι x.right = ι (1, x.right.2) := congrArg ι (Prod.ext hx.2 rfl)
    rw [SemidirectProduct.mul_left, hx_right, hy.1 x.right.2, map_mul, hx.1 b, hy.1 b]
  inv_mem' {x} hx := by
    refine ⟨?_, by simp [hx.2]⟩
    have hx_inv : x.right⁻¹ = (1, x.right.2⁻¹) := by
      have h1 : x.right = (1, x.right.2) := Prod.ext hx.2 rfl
      rw [h1, Prod.inv_mk, inv_one]
    have hinv_mem : x.left⁻¹ ∈ fixedByB ι := (fixedByB ι).inv_mem hx.1
    rw [SemidirectProduct.inv_left, hx_inv, hinv_mem x.right.2⁻¹]
    exact hinv_mem

/-- Membership in `centralizerProdSubgroup ι` means $g.\mathrm{left} \in C_P(B)$ and
$g.\mathrm{right}.1 = 1$. -/
@[simp]
theorem mem_centralizerProdSubgroup_iff {ι : A × B →* MulAut P} {g : P ⋊[ι] (A × B)} :
    g ∈ centralizerProdSubgroup ι ↔ g.left ∈ fixedByB ι ∧ g.right.1 = 1 := by
  rfl

/-- Direct-product isomorphism $Q \simeq C_P(B) \times B$. -/
def centralizerProdSubgroupMulEquiv (ι : A × B →* MulAut P) :
    centralizerProdSubgroup ι ≃* fixedByB ι × B where
  toFun g := (⟨g.1.left, g.2.1⟩, g.1.right.2)
  invFun p := ⟨⟨p.1.1, (1, p.2)⟩, ⟨p.1.2, rfl⟩⟩
  left_inv g := Subtype.ext <| SemidirectProduct.ext rfl (Prod.ext g.2.2.symm rfl)
  right_inv _ := rfl
  map_mul' g₁ g₂ := by
    have hg₁ : ι g₁.1.right = ι (1, g₁.1.right.2) := congrArg ι (Prod.ext g₁.2.2 rfl)
    ext
    · change (g₁.1 * g₂.1).left = g₁.1.left * g₂.1.left
      rw [SemidirectProduct.mul_left, hg₁, g₂.2.1 g₁.1.right.2]
    · rfl

/-- First ($C_P(B)$) projection of `centralizerProdSubgroupMulEquiv ι g`. -/
@[simp]
theorem coe_fst_centralizerProdSubgroupMulEquiv_apply {ι : A × B →* MulAut P}
    (g : centralizerProdSubgroup ι) :
    ((centralizerProdSubgroupMulEquiv ι g).1 : P) = g.1.left := by
  rfl

/-- Second ($B$) projection of `centralizerProdSubgroupMulEquiv ι g`. -/
@[simp]
theorem snd_centralizerProdSubgroupMulEquiv_apply {ι : A × B →* MulAut P}
    (g : centralizerProdSubgroup ι) :
    (centralizerProdSubgroupMulEquiv ι g).2 = g.1.right.2 := by
  rfl

/-- Left coordinate of `(centralizerProdSubgroupMulEquiv ι).symm p`. -/
@[simp]
theorem left_coe_centralizerProdSubgroupMulEquiv_symm {ι : A × B →* MulAut P}
    (p : fixedByB ι × B) :
    ((centralizerProdSubgroupMulEquiv ι).symm p : P ⋊[ι] (A × B)).left = p.1.1 := by
  rfl

/-- Right coordinate of `(centralizerProdSubgroupMulEquiv ι).symm p`. -/
@[simp]
theorem right_coe_centralizerProdSubgroupMulEquiv_symm {ι : A × B →* MulAut P}
    (p : fixedByB ι × B) :
    ((centralizerProdSubgroupMulEquiv ι).symm p : P ⋊[ι] (A × B)).right = (1, p.2) := by
  rfl

/-- The subgroup $Q = C_P(B) \times B$ is contained in $S = P \rtimes B$. -/
theorem centralizerProdSubgroup_le_sylowSubgroup (ι : A × B →* MulAut P) :
    centralizerProdSubgroup ι ≤ sylowSubgroup ι :=
  fun _ hg ↦ hg.2

/-- When $P$ and $B$ are $p$-groups, $Q = C_P(B) \times B$ is a $p$-group. -/
theorem isPGroup_centralizerProdSubgroup {p : ℕ} (hP : IsPGroup p P) (hB : IsPGroup p B)
    (ι : A × B →* MulAut P) : IsPGroup p (centralizerProdSubgroup ι) :=
  (isPGroup_sylowSubgroup hP hB ι).to_le (centralizerProdSubgroup_le_sylowSubgroup ι)

private def inrLeft (ι : A × B →* MulAut P) (a : A) : P ⋊[ι] (A × B) :=
  SemidirectProduct.inr (a, 1)

private lemma inrLeft_mem_coprimeSubgroup (ι : A × B →* MulAut P) (a : A) :
    inrLeft ι a ∈ coprimeSubgroup ι :=
  ⟨rfl, rfl⟩

private lemma inrLeft_mul (ι : A × B →* MulAut P) (a₁ a₂ : A) :
    inrLeft ι (a₁ * a₂) = inrLeft ι a₁ * inrLeft ι a₂ := by
  ext <;> simp [inrLeft]

private lemma inrLeft_one (ι : A × B →* MulAut P) :
    inrLeft ι (1 : A) = 1 := by
  ext <;> simp [inrLeft]

/-- If $A$ acts trivially on $C_P(B)$, then `coprimeSubgroup ι` centralizes
$Q = C_P(B) \times B$. -/
theorem coprimeSubgroup_le_centralizer {ι : A × B →* MulAut P}
    (htriv : ∀ (a : A) (x : P), (∀ b : B, ι (1, b) x = x) → ι (a, 1) x = x) :
    coprimeSubgroup ι ≤
      Subgroup.centralizer (centralizerProdSubgroup ι : Set (P ⋊[ι] (A × B))) := by
  intro g hg
  rw [Subgroup.mem_centralizer_iff]
  intro q hq
  have hg_eq : g = ⟨1, (g.right.1, 1)⟩ :=
    SemidirectProduct.ext hg.1 (Prod.ext rfl hg.2)
  have hq_eq : q = ⟨q.left, (1, q.right.2)⟩ :=
    SemidirectProduct.ext rfl (Prod.ext hq.2 rfl)
  have hfix : ι (g.right.1, 1) q.left = q.left := htriv g.right.1 q.left hq.1
  rw [hg_eq, hq_eq]
  refine SemidirectProduct.ext ?_ ?_
  · simp [SemidirectProduct.mul_left, hfix]
  · ext <;> simp [SemidirectProduct.mul_right]

/-- The subgroup $Q = C_P(B) \times B$ is self-centralizing in $S = P \rtimes B$:
$C_S(Q) = S \cap C_G(Q) \le Q$. -/
theorem sylowSubgroup_inf_centralizer_le (ι : A × B →* MulAut P) :
    sylowSubgroup ι ⊓ Subgroup.centralizer (centralizerProdSubgroup ι : Set (P ⋊[ι] (A × B))) ≤
      centralizerProdSubgroup ι := by
  intro g hg
  obtain ⟨hgS, hgC⟩ := Subgroup.mem_inf.mp hg
  rw [Subgroup.mem_centralizer_iff] at hgC
  refine ⟨fun b ↦ ?_, hgS⟩
  have hb_mem : (SemidirectProduct.inr (1, b) : P ⋊[ι] (A × B)) ∈ centralizerProdSubgroup ι :=
    ⟨(fixedByB ι).one_mem, rfl⟩
  have hcomm := congrArg SemidirectProduct.left (hgC (SemidirectProduct.inr (1, b)) hb_mem)
  simpa [SemidirectProduct.mul_left] using hcomm

/-- If $A$ acts trivially on $C_P(B)$, then the centralizer $C_G(Q)$ decomposes as the direct
product $C_S(Q) \times A$. -/
def centralizerQMulEquiv {ι : A × B →* MulAut P}
    (htriv : ∀ (a : A) (x : P), (∀ b : B, ι (1, b) x = x) → ι (a, 1) x = x) :
    Subgroup.centralizer (centralizerProdSubgroup ι : Set (P ⋊[ι] (A × B))) ≃*
      ↥(sylowSubgroup ι ⊓
        Subgroup.centralizer (centralizerProdSubgroup ι : Set (P ⋊[ι] (A × B)))) × A where
  toFun g :=
    (⟨g.1 * inrLeft ι g.1.right.1⁻¹,
        Subgroup.mem_inf.mpr
          ⟨by simp [inrLeft, SemidirectProduct.mul_right],
            mul_mem g.2 (coprimeSubgroup_le_centralizer htriv
              (inrLeft_mem_coprimeSubgroup ι g.1.right.1⁻¹))⟩⟩,
      g.1.right.1)
  invFun p :=
    ⟨p.1.1 * inrLeft ι p.2,
      mul_mem (Subgroup.mem_inf.mp p.1.2).2
        (coprimeSubgroup_le_centralizer htriv (inrLeft_mem_coprimeSubgroup ι p.2))⟩
  left_inv g := by
    apply Subtype.ext
    change (g.1 * inrLeft ι g.1.right.1⁻¹) * inrLeft ι g.1.right.1 = g.1
    rw [mul_assoc, ← inrLeft_mul, inv_mul_cancel, inrLeft_one, mul_one]
  right_inv p := by
    have hpS : p.1.1.right.1 = 1 := (Subgroup.mem_inf.mp p.1.2).1
    have hfst : (p.1.1 * inrLeft ι p.2).right.1 = p.2 := by
      simp [inrLeft, SemidirectProduct.mul_right, hpS]
    refine Prod.ext (Subtype.ext ?_) hfst
    change (p.1.1 * inrLeft ι p.2) * inrLeft ι (p.1.1 * inrLeft ι p.2).right.1⁻¹ = p.1.1
    rw [hfst, mul_assoc, ← inrLeft_mul, mul_inv_cancel, inrLeft_one, mul_one]
  map_mul' g₁ g₂ := by
    refine Prod.ext (Subtype.ext ?_) rfl
    let s₁ : P ⋊[ι] (A × B) := g₁.1 * inrLeft ι g₁.1.right.1⁻¹
    let s₂ : P ⋊[ι] (A × B) := g₂.1 * inrLeft ι g₂.1.right.1⁻¹
    have hs₂_mem : s₂ ∈ sylowSubgroup ι ⊓
        Subgroup.centralizer (centralizerProdSubgroup ι : Set (P ⋊[ι] (A × B))) :=
      Subgroup.mem_inf.mpr
        ⟨by simp [s₂, inrLeft, SemidirectProduct.mul_right],
          mul_mem g₂.2 (coprimeSubgroup_le_centralizer htriv
            (inrLeft_mem_coprimeSubgroup ι g₂.1.right.1⁻¹))⟩
    have hs₂Q : s₂ ∈ centralizerProdSubgroup ι := sylowSubgroup_inf_centralizer_le ι hs₂_mem
    have ha₁C : inrLeft ι g₁.1.right.1 ∈
        Subgroup.centralizer (centralizerProdSubgroup ι : Set (P ⋊[ι] (A × B))) :=
      coprimeSubgroup_le_centralizer htriv (inrLeft_mem_coprimeSubgroup ι g₁.1.right.1)
    have hcomm : s₂ * inrLeft ι g₁.1.right.1 = inrLeft ι g₁.1.right.1 * s₂ :=
      Subgroup.mem_centralizer_iff.mp ha₁C s₂ hs₂Q
    have hg₁_eq : g₁.1 = s₁ * inrLeft ι g₁.1.right.1 := by
      simp only [s₁, mul_assoc, ← inrLeft_mul, inv_mul_cancel, inrLeft_one, mul_one]
    have hg₂_eq : g₂.1 = s₂ * inrLeft ι g₂.1.right.1 := by
      simp only [s₂, mul_assoc, ← inrLeft_mul, inv_mul_cancel, inrLeft_one, mul_one]
    change (g₁.1 * g₂.1) * inrLeft ι (g₁.1 * g₂.1).right.1⁻¹ = s₁ * s₂
    rw [SemidirectProduct.mul_right, Prod.fst_mul, mul_inv_rev, inrLeft_mul]
    calc
      (g₁.1 * g₂.1) * (inrLeft ι g₂.1.right.1⁻¹ * inrLeft ι g₁.1.right.1⁻¹)
        = ((s₁ * inrLeft ι g₁.1.right.1) * (s₂ * inrLeft ι g₂.1.right.1)) *
            (inrLeft ι g₂.1.right.1⁻¹ * inrLeft ι g₁.1.right.1⁻¹) := by
            nth_rw 1 [hg₁_eq, hg₂_eq]
      _ = s₁ * (inrLeft ι g₁.1.right.1 * s₂) *
            (inrLeft ι g₂.1.right.1 * inrLeft ι g₂.1.right.1⁻¹) *
            inrLeft ι g₁.1.right.1⁻¹ := by
            simp only [mul_assoc]
      _ = s₁ * (s₂ * inrLeft ι g₁.1.right.1) * inrLeft ι g₁.1.right.1⁻¹ := by
            rw [← hcomm, ← inrLeft_mul, mul_inv_cancel, inrLeft_one, mul_one]
      _ = s₁ * s₂ := by
            rw [mul_assoc s₁ (s₂ * _), mul_assoc s₂, ← inrLeft_mul, mul_inv_cancel,
              inrLeft_one, mul_one]

/-- Left coordinate of the $C_S(Q)$-factor of `centralizerQMulEquiv htriv g`. -/
@[simp]
theorem left_coe_fst_centralizerQMulEquiv_apply {ι : A × B →* MulAut P}
    {htriv : ∀ (a : A) (x : P), (∀ b : B, ι (1, b) x = x) → ι (a, 1) x = x}
    (g : Subgroup.centralizer (centralizerProdSubgroup ι : Set (P ⋊[ι] (A × B)))) :
    (((centralizerQMulEquiv htriv g).1 : P ⋊[ι] (A × B))).left = g.1.left := by
  simp [centralizerQMulEquiv, inrLeft]

/-- Right coordinate of the $C_S(Q)$-factor of `centralizerQMulEquiv htriv g`. -/
@[simp]
theorem right_coe_fst_centralizerQMulEquiv_apply {ι : A × B →* MulAut P}
    {htriv : ∀ (a : A) (x : P), (∀ b : B, ι (1, b) x = x) → ι (a, 1) x = x}
    (g : Subgroup.centralizer (centralizerProdSubgroup ι : Set (P ⋊[ι] (A × B)))) :
    (((centralizerQMulEquiv htriv g).1 : P ⋊[ι] (A × B))).right = (1, g.1.right.2) := by
  ext <;> simp [centralizerQMulEquiv, inrLeft]

/-- Projection onto the $A$-factor of `centralizerQMulEquiv htriv g`. -/
@[simp]
theorem snd_centralizerQMulEquiv_apply {ι : A × B →* MulAut P}
    {htriv : ∀ (a : A) (x : P), (∀ b : B, ι (1, b) x = x) → ι (a, 1) x = x}
    (g : Subgroup.centralizer (centralizerProdSubgroup ι : Set (P ⋊[ι] (A × B)))) :
    (centralizerQMulEquiv htriv g).2 = g.1.right.1 := by
  rfl

/-- Inverse formula for `centralizerQMulEquiv htriv`. -/
@[simp]
theorem coe_centralizerQMulEquiv_symm_apply {ι : A × B →* MulAut P}
    {htriv : ∀ (a : A) (x : P), (∀ b : B, ι (1, b) x = x) → ι (a, 1) x = x}
    (p : ↥(sylowSubgroup ι ⊓
      Subgroup.centralizer (centralizerProdSubgroup ι : Set (P ⋊[ι] (A × B)))) × A) :
    ((centralizerQMulEquiv htriv).symm p : P ⋊[ι] (A × B)) =
      p.1.1 * SemidirectProduct.inr (p.2, 1) := by
  rfl

/-- When $P$ and $B$ are $p$-groups, the subgroup $C_S(Q) = S \cap C_G(Q)$ is a $p$-group. -/
theorem isPGroup_sylowSubgroup_inf_centralizer {p : ℕ} (hP : IsPGroup p P) (hB : IsPGroup p B)
    (ι : A × B →* MulAut P) :
    IsPGroup p
      ↥(sylowSubgroup ι ⊓
        Subgroup.centralizer (centralizerProdSubgroup ι : Set (P ⋊[ι] (A × B)))) :=
  (isPGroup_sylowSubgroup hP hB ι).to_inf_left

end General

/-! ### Bridge for commuting subgroups $A, B \le \mathrm{Aut}(P)$ -/

section Subgroups

variable {P : Type*} [Group P]

/-- For commuting subgroups $A, B \le \mathrm{Aut}(P)$, the multiplication map
$(a, b) \mapsto a \cdot b$ defines a group homomorphism $A \times B \to \mathrm{Aut}(P)$. -/
def prodMulAutHom {A B : Subgroup (MulAut P)} (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) :
    A × B →* MulAut P where
  toFun x := x.1.1 * x.2.1
  map_one' := mul_one 1
  map_mul' x y :=
    (hcomm y.1.1 y.1.2 x.2.1 x.2.2).mul_mul_mul_comm x.1.1 y.2.1

/-- Evaluation of `prodMulAutHom hcomm` at a pair $x = (a, b) \in A \times B$. -/
@[simp]
theorem prodMulAutHom_apply {A B : Subgroup (MulAut P)}
    {hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b} (x : A × B) :
    prodMulAutHom hcomm x = x.1.1 * x.2.1 := by
  rfl

/-- Composition of `prodMulAutHom hcomm` with `MonoidHom.inl A B` is `A.subtype`. -/
@[simp]
theorem prodMulAutHom_inl {A B : Subgroup (MulAut P)}
    {hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b} :
    (prodMulAutHom hcomm).comp (MonoidHom.inl A B) = A.subtype := by
  ext a
  simp

/-- Composition of `prodMulAutHom hcomm` with `MonoidHom.inr A B` is `B.subtype`. -/
@[simp]
theorem prodMulAutHom_inr {A B : Subgroup (MulAut P)}
    {hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b} :
    (prodMulAutHom hcomm).comp (MonoidHom.inr A B) = B.subtype := by
  ext b
  simp

/-- If $A, B \le \mathrm{Aut}(P)$ commute elementwise for a finite group $P$, $B$ is a $p$-group,
and $p \nmid |A|$, then `prodMulAutHom hcomm` is injective, realizing $A \times B$ as a subgroup
of $\mathrm{Aut}(P)$. -/
theorem prodMulAutHom_injective {p : ℕ} [Fact p.Prime] [Finite P]
    {A B : Subgroup (MulAut P)} (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    (hA : ¬ p ∣ Nat.card A) (hB : IsPGroup p B) :
    Function.Injective (prodMulAutHom hcomm) := by
  have : Finite (MulAut P) :=
    Finite.of_injective (fun e : MulAut P ↦ (e : P → P)) DFunLike.coe_injective
  have : Finite A := Subtype.finite
  let _ := Fintype.ofFinite A
  rw [injective_iff_map_eq_one]
  rintro ⟨a, b⟩ hab
  rw [prodMulAutHom_apply] at hab
  have ha_memB : a.1 ∈ B := by
    rw [eq_inv_of_mul_eq_one_left hab]
    exact B.inv_mem b.2
  obtain ⟨k, hk⟩ := hB ⟨a.1, ha_memB⟩
  have ha_val_pow : a.1 ^ p ^ k = 1 := by
    simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hk
  have ha_pow : a ^ p ^ k = 1 := Subtype.ext ha_val_pow
  have hdvd₁ : orderOf a ∣ p ^ k := orderOf_dvd_of_pow_eq_one ha_pow
  have hdvd₂ : orderOf a ∣ Nat.card A := by
    rw [Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  have hcop : (p ^ k).Coprime (Nat.card A) :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hA).pow_left k
  have ha1 : a = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hdvd₁ hdvd₂)
  subst ha1
  rw [Subgroup.coe_one, one_mul] at hab
  exact Prod.ext rfl (Subtype.ext hab)

end Subgroups

/-! ### Concrete non-vacuity witness on $(\mathbb{Z}/3\mathbb{Z})^2$ -/

section NonVacuity

/-- The shear automorphism $(x, y) \mapsto (x + y, y)$ on
$\mathrm{Multiplicative}(\mathrm{ZMod}\;3 \times \mathrm{ZMod}\;3)$. -/
def shearAutZMod3 : MulAut (Multiplicative (ZMod 3 × ZMod 3)) where
  toFun v := Multiplicative.ofAdd ((Multiplicative.toAdd v).1 + (Multiplicative.toAdd v).2,
    (Multiplicative.toAdd v).2)
  invFun v := Multiplicative.ofAdd ((Multiplicative.toAdd v).1 - (Multiplicative.toAdd v).2,
    (Multiplicative.toAdd v).2)
  left_inv v := by
    change Multiplicative.ofAdd
      (((Multiplicative.toAdd v).1 + (Multiplicative.toAdd v).2) - (Multiplicative.toAdd v).2,
        (Multiplicative.toAdd v).2) = v
    simp
  right_inv v := by
    change Multiplicative.ofAdd
      (((Multiplicative.toAdd v).1 - (Multiplicative.toAdd v).2) + (Multiplicative.toAdd v).2,
        (Multiplicative.toAdd v).2) = v
    simp
  map_mul' u v := by
    change Multiplicative.ofAdd
      (((Multiplicative.toAdd u).1 + (Multiplicative.toAdd v).1) +
        ((Multiplicative.toAdd u).2 + (Multiplicative.toAdd v).2),
        (Multiplicative.toAdd u).2 + (Multiplicative.toAdd v).2) =
      Multiplicative.ofAdd
        (((Multiplicative.toAdd u).1 + (Multiplicative.toAdd u).2) +
          ((Multiplicative.toAdd v).1 + (Multiplicative.toAdd v).2),
          (Multiplicative.toAdd u).2 + (Multiplicative.toAdd v).2)
    congr 1
    ext
    · ring
    · rfl

/-- Additive action formula for `shearAutZMod3`. -/
@[simp]
theorem toAdd_shearAutZMod3_apply (x y : ZMod 3) :
    Multiplicative.toAdd (shearAutZMod3 (Multiplicative.ofAdd (x, y))) = (x + y, y) := by
  rfl

/-- Additive inverse action formula for `shearAutZMod3.symm`. -/
@[simp]
theorem toAdd_shearAutZMod3_symm_apply (x y : ZMod 3) :
    Multiplicative.toAdd (shearAutZMod3.symm (Multiplicative.ofAdd (x, y))) = (x - y, y) := by
  rfl

/-- The cyclic subgroup of order $3$ generated by `shearAutZMod3`. -/
def shearSubgroupZMod3 : Subgroup (MulAut (Multiplicative (ZMod 3 × ZMod 3))) :=
  Subgroup.zpowers shearAutZMod3

/-- Explicit definition of `shearSubgroupZMod3` as `Subgroup.zpowers shearAutZMod3`. -/
theorem shearSubgroupZMod3_def :
    shearSubgroupZMod3 = Subgroup.zpowers shearAutZMod3 := by
  rfl

/-- Membership in `shearSubgroupZMod3` reduces to `Subgroup.zpowers shearAutZMod3`. -/
@[simp]
theorem mem_shearSubgroupZMod3_iff {φ : MulAut (Multiplicative (ZMod 3 × ZMod 3))} :
    φ ∈ shearSubgroupZMod3 ↔ φ ∈ Subgroup.zpowers shearAutZMod3 := by
  rfl

/-- Elements of the trivial subgroup $\bot$ commute with elements of `shearSubgroupZMod3`. -/
theorem comm_bot_shearSubgroupZMod3 :
    ∀ a ∈ (⊥ : Subgroup (MulAut (Multiplicative (ZMod 3 × ZMod 3)))),
      ∀ b ∈ shearSubgroupZMod3, Commute a b := by
  rintro a rfl _ _
  exact Commute.one_left _

private lemma shearAutZMod3_pow_three : shearAutZMod3 ^ 3 = 1 := by
  refine MulEquiv.ext fun v ↦ ?_
  let x := (Multiplicative.toAdd v).1
  let y := (Multiplicative.toAdd v).2
  have hv : v = Multiplicative.ofAdd (x, y) := by
    rw [← ofAdd_toAdd v]
  rw [hv, pow_three]
  change shearAutZMod3 (shearAutZMod3 (shearAutZMod3 (Multiplicative.ofAdd (x, y)))) =
    Multiplicative.ofAdd (x, y)
  have h1 : shearAutZMod3 (Multiplicative.ofAdd (x, y)) = Multiplicative.ofAdd (x + y, y) := rfl
  have h2 : shearAutZMod3 (Multiplicative.ofAdd (x + y, y)) =
      Multiplicative.ofAdd (x + y + y, y) := rfl
  have h3 : shearAutZMod3 (Multiplicative.ofAdd (x + y + y, y)) =
      Multiplicative.ofAdd (x + y + y + y, y) := rfl
  rw [h1, h2, h3]
  have h3y : x + y + y + y = x + (3 : ZMod 3) * y := by ring
  rw [h3y]
  have hzero : (3 : ZMod 3) = 0 := by decide
  rw [hzero, zero_mul, add_zero]

private lemma shearAutZMod3_ne_one : shearAutZMod3 ≠ 1 := by
  intro h
  have heval := congrArg (fun φ : MulAut (Multiplicative (ZMod 3 × ZMod 3)) ↦
    (Multiplicative.toAdd (φ (Multiplicative.ofAdd (0, 1)))).1) h
  simp only [toAdd_shearAutZMod3_apply, zero_add, MulAut.one_apply, toAdd_ofAdd] at heval
  exact one_ne_zero heval

private lemma orderOf_shearAutZMod3 : orderOf shearAutZMod3 = 3 := by
  have hdvd : orderOf shearAutZMod3 ∣ 3 := orderOf_dvd_of_pow_eq_one shearAutZMod3_pow_three
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · exact absurd (orderOf_eq_one_iff.mp h1) shearAutZMod3_ne_one
  · exact h3

private lemma isPGroup_shearSubgroupZMod3 : IsPGroup 3 shearSubgroupZMod3 := by
  apply IsPGroup.of_card (n := 1)
  rw [shearSubgroupZMod3, Nat.card_zpowers, orderOf_shearAutZMod3, pow_one]

private def autFixSubgroup {G : Type*} [Group G] (x : G) : Subgroup (MulAut G) where
  carrier := {φ | φ x = x}
  one_mem' := rfl
  mul_mem' {φ ψ} hφ hψ := by
    change φ (ψ x) = x
    rw [hψ, hφ]
  inv_mem' {φ} hφ := by
    change φ.symm x = x
    nth_rw 1 [← hφ]
    exact φ.symm_apply_apply x

/-- Concrete non-vacuity witness on $P = \mathrm{Multiplicative}(\mathrm{ZMod}\;3 \times
\mathrm{ZMod}\;3)$ at $p = 3$ with the order-$3$ shear subgroup $B = \langle \sigma \rangle$ and
trivial $3'$-complement $A = \bot$: $Q = C_P(B) \times B$ is strictly nontrivial ($1 < |Q|$) and
strictly smaller than $S = P \rtimes B$ ($|Q| < |S|$). -/
theorem natCard_shearZMod3_lt :
    Function.Injective (prodMulAutHom comm_bot_shearSubgroupZMod3) ∧
      1 < Nat.card (centralizerProdSubgroup (prodMulAutHom comm_bot_shearSubgroupZMod3)) ∧
      Nat.card (centralizerProdSubgroup (prodMulAutHom comm_bot_shearSubgroupZMod3)) <
        Nat.card (sylowSubgroup (prodMulAutHom comm_bot_shearSubgroupZMod3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let ι := prodMulAutHom comm_bot_shearSubgroupZMod3
  have hA : ¬ 3 ∣ Nat.card (⊥ : Subgroup (MulAut (Multiplicative (ZMod 3 × ZMod 3)))) := by
    rw [Subgroup.card_bot]
    decide
  have hι : Function.Injective ι :=
    prodMulAutHom_injective comm_bot_shearSubgroupZMod3 hA isPGroup_shearSubgroupZMod3
  have hcardB : Nat.card shearSubgroupZMod3 = 3 := by
    rw [shearSubgroupZMod3, Nat.card_zpowers, orderOf_shearAutZMod3]
  have hcardP : Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hcardFixed : Nat.card (fixedByB ι) = 3 := by
    let e : fixedByB ι ≃ ZMod 3 :=
      { toFun := fun x ↦ (Multiplicative.toAdd x.1).1
        invFun := fun c ↦
          ⟨Multiplicative.ofAdd (c, 0), by
            have hle : shearSubgroupZMod3 ≤
                autFixSubgroup (Multiplicative.ofAdd (c, (0 : ZMod 3))) := by
              rw [shearSubgroupZMod3, Subgroup.zpowers_le]
              change shearAutZMod3 (Multiplicative.ofAdd (c, 0)) = Multiplicative.ofAdd (c, 0)
              change Multiplicative.ofAdd (c + 0, (0 : ZMod 3)) = Multiplicative.ofAdd (c, 0)
              simp
            intro b
            have hb : b.1 (Multiplicative.ofAdd (c, 0)) = Multiplicative.ofAdd (c, 0) := hle b.2
            simpa [ι] using hb⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          have hx := x.2 ⟨shearAutZMod3, Subgroup.mem_zpowers shearAutZMod3⟩
          have hshear : shearAutZMod3 x.1 = x.1 := by simpa [ι] using hx
          let a := (Multiplicative.toAdd x.1).1
          let b := (Multiplicative.toAdd x.1).2
          have hx_eq : x.1 = Multiplicative.ofAdd (a, b) := by
            rw [← ofAdd_toAdd x.1]
          rw [hx_eq] at hshear ⊢
          have hadd := congrArg (fun u ↦ (Multiplicative.toAdd u).1) hshear
          simp only [toAdd_shearAutZMod3_apply, toAdd_ofAdd] at hadd
          have hb0 : b = 0 := by
            calc
              b = (a + b) - a := by ring
              _ = a - a := by rw [hadd]
              _ = 0 := sub_self a
          rw [hb0]
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_zmod]
  refine ⟨hι, ?_, ?_⟩
  · rw [Nat.card_congr (centralizerProdSubgroupMulEquiv ι).toEquiv, Nat.card_prod,
      hcardFixed, hcardB]
    decide
  · rw [Nat.card_congr (centralizerProdSubgroupMulEquiv ι).toEquiv, Nat.card_prod,
      natCard_sylowSubgroup hι, hcardFixed, hcardP, hcardB]
    decide

end NonVacuity

end Papers.arxiv_2105_07954

end
