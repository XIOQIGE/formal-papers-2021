module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Idempotent
public import Papers.arxiv_2109_12620.ChainMobius
public import Papers.arxiv_2109_12620.GhostMap

/-!
# Primitive Idempotents of $\mathbb{Q} B_n(G)$ and Explicit Möbius Formulas

This module formalizes Section 4A (lines 766–822) and Corollary 4.4(2) (lines 871–874) of Ibrahima
Tounkara, *Simplicial Burnside ring* (`arXiv:2109.12620`), under standard Lean axioms:

- Construction of the orthogonal primitive idempotents $e^G_o \in \mathbb{Q} \otimes_{\mathbb{Z}}
  B_n(G)$ (`ratPrimitiveIdempotent o`, and `sliceRatIdempotent S` for an $n$-slice
  $\bar{\mathcal{S}}$) via the rational ghost isomorphism $\mathbb{Q}\Phi_n^G$, completeness of
  their decomposition of unity, orthogonality, primitivity, uniqueness among primitive idempotents,
  and the resulting $\mathbb{Q}$-basis `ratPrimitiveIdempotentBasis` (lines 768–774).
- Gluck–Yoshida–Bouc explicit Möbius formula expressing $e^G_{\bar{\mathcal{S}}}$ on the poset
  $(\Pi_n(G), \preceq)$ (Proposition 4.1, lines 779–799).
- Multiplicative characterization of $e^G_{\bar{\mathcal{S}}}$ and its rational multiples
  (Proposition 4.2, lines 801–822).
- Interleaved subgroup-lattice Möbius formula expressing $e^G_{\bar{\mathcal{S}}}$ in terms of
  $\mu(T_i, S_i)$ over interleaved chains $T_0 \le S_0 \le \dots \le T_n \le S_n$
  (Corollary 4.4(2), lines 871–874), together with the $n = 0$ Gluck–Yoshida specialization.

## Main declarations

- `Papers.arxiv_2109_12620.ratPrimitiveIdempotent`,
  `Papers.arxiv_2109_12620.sliceRatIdempotent`: primitive idempotents $e^G_o$ and
  $e^G_{\bar{\mathcal{S}}}$ in $\mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$.
- `Papers.arxiv_2109_12620.simplexMarkOrbitRatAlgHom_ratPrimitiveIdempotent`,
  `Papers.arxiv_2109_12620.isIdempotentElem_ratPrimitiveIdempotent`,
  `Papers.arxiv_2109_12620.ratPrimitiveIdempotent_mul_eq`,
  `Papers.arxiv_2109_12620.sum_ratPrimitiveIdempotent`,
  `Papers.arxiv_2109_12620.eq_sum_ratPrimitiveIdempotent`,
  `Papers.arxiv_2109_12620.isPrimitive_ratPrimitiveIdempotent`,
  `Papers.arxiv_2109_12620.existsUnique_eq_ratPrimitiveIdempotent_of_isPrimitive`,
  `Papers.arxiv_2109_12620.ratPrimitiveIdempotentBasis`,
  `Papers.arxiv_2109_12620.exists_ratPrimitiveIdempotent_basis`: idempotent properties,
  primitivity, and $\mathbb{Q}$-basis of $\mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$.
- `Papers.arxiv_2109_12620.ratPrimitiveIdempotent_eq_mobius_sum`: explicit Möbius formula on
  $(\Pi_n(G), \preceq)$.
- `Papers.arxiv_2109_12620.mul_ratPrimitiveIdempotent_eq`,
  `Papers.arxiv_2109_12620.eq_smul_ratPrimitiveIdempotent_of_forall_mul`,
  `Papers.arxiv_2109_12620.mul_ratPrimitiveIdempotent_iff`,
  `Papers.arxiv_2109_12620.ratPrimitiveIdempotent_unique_of_isIdempotentElem`:
  multiplicative characterization of $e^G_o$.
- `Papers.arxiv_2109_12620.ratPrimitiveIdempotent_eq_interleaved_mobius_sum`: interleaved
  subgroup-lattice Möbius formula.

## Source correspondence

- `Simplicial_Burnside.tex` (`arXiv:2109.12620`, §4):
  - Primitive idempotents (L768–774): `ratPrimitiveIdempotent`, `sliceRatIdempotent`,
    `simplexMarkOrbitRatAlgHom_ratPrimitiveIdempotent`, `isIdempotentElem_ratPrimitiveIdempotent`,
    `ratPrimitiveIdempotent_mul_eq`, `sum_ratPrimitiveIdempotent`,
    `eq_sum_ratPrimitiveIdempotent`, `ratPrimitiveIdempotent_ne_zero`,
    `isPrimitive_ratPrimitiveIdempotent`, `existsUnique_eq_ratPrimitiveIdempotent_of_isPrimitive`,
    `linearIndependent_ratPrimitiveIdempotent`, `ratPrimitiveIdempotentBasis`,
    `exists_ratPrimitiveIdempotent_basis`.
  - Proposition 4.1 (L779–799): `ratPrimitiveIdempotent_eq_mobius_sum`,
    `sliceRatIdempotent_eq_mobius_sum`.
  - Proposition 4.2 (L801–822): `mul_ratPrimitiveIdempotent_eq`,
    `eq_smul_ratPrimitiveIdempotent_of_forall_mul`, `mul_ratPrimitiveIdempotent_iff`,
    `ratPrimitiveIdempotent_unique_of_isIdempotentElem`.
  - Corollary 4.4(2) (L871–874) and $n = 0$ remark (L801–802):
    `ratPrimitiveIdempotent_eq_interleaved_mobius_sum`,
    `sliceRatIdempotent_eq_interleaved_mobius_sum`, `ratPrimitiveIdempotent_zero_eq_mobius_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_12620

open scoped TensorProduct Pointwise Papers.arxiv_2109_12620

universe u

/-- Scoped `Fintype` instance on the poset $\Pi_n(G)$ of $n$-slices of a finite group $G$. -/
noncomputable scoped instance instFintypeSlice {n : ℕ} {G : Type u} [Group G] [Finite G] :
    Fintype (Slice n G) :=
  Fintype.ofFinite _

/-- Scoped classical decidability fallback for `IsInterleavedChain` on $n$-slices when no
decidable subgroup inclusion instance is present. -/
noncomputable scoped instance (priority := 100) instDecidableIsInterleavedChainSlice
    {n : ℕ} {G : Type u} [Group G] (T S : Slice n G) : Decidable (IsInterleavedChain T S) :=
  Classical.propDecidable _

/-! ### Primitive idempotents $e^G_o \in \mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$ -/

section PrimitiveIdempotents

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

private lemma simplexMarkOrbitRatAlgHom_eq_ghostMapRatAlgEquiv_apply (o : SliceOrbit n G)
    (z : ℚ ⊗[ℤ] SimplicialBurnside n G) :
    simplexMarkOrbitRatAlgHom o z = ghostMapRatAlgEquiv n G z o := by
  induction z using TensorProduct.inductionOn with
  | tmul q x =>
    rw [ghostMapRatAlgEquiv_apply, ghostMapRatAlgHom_tmul, simplexMarkOrbitRatAlgHom_tmul,
      ghostMap_apply]
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, Pi.add_apply, h₁, h₂]

/-- The primitive idempotent $e^G_o \in \mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$ associated to
a slice orbit $o \in [\Pi_n(G)]$, defined as the preimage of the indicator function
$\delta_{o, -}$ under the rational ghost isomorphism $\mathbb{Q}\Phi_n^G$. -/
noncomputable def ratPrimitiveIdempotent (o : SliceOrbit n G) :
    ℚ ⊗[ℤ] SimplicialBurnside n G := by
  classical
  exact (ghostMapRatAlgEquiv n G).symm (Pi.single o 1)

lemma ratPrimitiveIdempotent_def (o : SliceOrbit n G) :
    ratPrimitiveIdempotent o =
      (ghostMapRatAlgEquiv n G).symm
        (fun o' ↦ @ite ℚ (o' = o) (Classical.propDecidable _) 1 0) := by
  classical
  dsimp only [ratPrimitiveIdempotent]
  congr 1; ext o'; simp [Pi.single_apply]

/-- The primitive idempotent $e^G_{\bar{\mathcal{S}}} \in \mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$
associated to an $n$-slice $\bar{\mathcal{S}} \in \Pi_n(G)$. -/
noncomputable def sliceRatIdempotent (S : Slice n G) : ℚ ⊗[ℤ] SimplicialBurnside n G :=
  ratPrimitiveIdempotent (SliceOrbit.mk S)

lemma sliceRatIdempotent_def (S : Slice n G) :
    sliceRatIdempotent S = ratPrimitiveIdempotent (SliceOrbit.mk S) := by rfl

@[simp]
theorem sliceRatIdempotent_smul (g : G) (S : Slice n G) :
    sliceRatIdempotent (g • S) = sliceRatIdempotent S := by
  rw [sliceRatIdempotent_def, SliceOrbit.mk_smul, ← sliceRatIdempotent_def]

/-- Conjugate $n$-slices $\bar{\mathcal{S}} =_G \bar{\mathcal{T}}$ define the same rational
primitive idempotent. -/
theorem sliceRatIdempotent_eq_of_isConjSlice {S T : Slice n G} (h : IsConjSlice S T) :
    sliceRatIdempotent S = sliceRatIdempotent T := by
  rw [sliceRatIdempotent_def, sliceRatIdempotent_def, SliceOrbit.mk_eq_mk_iff.mpr h]

@[simp]
theorem ghostMapRatAlgEquiv_ratPrimitiveIdempotent (o : SliceOrbit n G) :
    ghostMapRatAlgEquiv n G (ratPrimitiveIdempotent o) =
      fun o' ↦ @ite ℚ (o' = o) (Classical.propDecidable _) 1 0 := by
  rw [ratPrimitiveIdempotent_def, AlgEquiv.apply_symm_apply]

@[simp]
theorem simplexMarkOrbitRatAlgHom_ratPrimitiveIdempotent (o' o : SliceOrbit n G) :
    simplexMarkOrbitRatAlgHom o' (ratPrimitiveIdempotent o) =
      @ite ℚ (o' = o) (Classical.propDecidable _) 1 0 := by
  rw [simplexMarkOrbitRatAlgHom_eq_ghostMapRatAlgEquiv_apply,
    ghostMapRatAlgEquiv_ratPrimitiveIdempotent]

/-- Evaluation of $\mathbb{Q}\phi_o$ on $e^G_o$ equals $1$. -/
theorem simplexMarkOrbitRatAlgHom_ratPrimitiveIdempotent_self (o : SliceOrbit n G) :
    simplexMarkOrbitRatAlgHom o (ratPrimitiveIdempotent o) = 1 := by classical simp

/-- Evaluation of $\mathbb{Q}\phi_{o'}$ on $e^G_o$ vanishes whenever $o' \neq o$. -/
theorem simplexMarkOrbitRatAlgHom_ratPrimitiveIdempotent_of_ne {o' o : SliceOrbit n G}
    (h : o' ≠ o) : simplexMarkOrbitRatAlgHom o' (ratPrimitiveIdempotent o) = 0 := by
  classical simp [h]

/-- Evaluation of $\mathbb{Q}\phi_{\bar{\mathcal{K}}}$ on $e^G_{\bar{\mathcal{S}}}$ equals $1$
when $\bar{\mathcal{K}} =_G \bar{\mathcal{S}}$. -/
theorem simplexMarkOrbitRatAlgHom_sliceRatIdempotent_of_isConjSlice {K S : Slice n G}
    (h : IsConjSlice K S) :
    simplexMarkOrbitRatAlgHom (SliceOrbit.mk K) (sliceRatIdempotent S) = 1 := by
  rw [sliceRatIdempotent_def, SliceOrbit.mk_eq_mk_iff.mpr h,
    simplexMarkOrbitRatAlgHom_ratPrimitiveIdempotent_self]

/-- Evaluation of $\mathbb{Q}\phi_{\bar{\mathcal{K}}}$ on $e^G_{\bar{\mathcal{S}}}$ vanishes
when $\bar{\mathcal{K}}$ and $\bar{\mathcal{S}}$ are not $G$-conjugate. -/
theorem simplexMarkOrbitRatAlgHom_sliceRatIdempotent_of_not_isConjSlice {K S : Slice n G}
    (h : ¬ IsConjSlice K S) :
    simplexMarkOrbitRatAlgHom (SliceOrbit.mk K) (sliceRatIdempotent S) = 0 := by
  rw [sliceRatIdempotent_def]
  exact simplexMarkOrbitRatAlgHom_ratPrimitiveIdempotent_of_ne
    (fun heq ↦ h (SliceOrbit.mk_eq_mk_iff.mp heq))

/-- Each primitive idempotent $e^G_o$ is nonzero. -/
theorem ratPrimitiveIdempotent_ne_zero (o : SliceOrbit n G) : ratPrimitiveIdempotent o ≠ 0 := by
  intro h0
  have h1 := simplexMarkOrbitRatAlgHom_ratPrimitiveIdempotent_self o
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- Each $e^G_o \in \mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$ is an idempotent element. -/
theorem isIdempotentElem_ratPrimitiveIdempotent (o : SliceOrbit n G) :
    IsIdempotentElem (ratPrimitiveIdempotent o) := by
  classical
  rw [isIdempotentElem_iff]
  apply (ghostMapRatAlgEquiv n G).injective
  ext o'
  rw [map_mul, Pi.mul_apply, ghostMapRatAlgEquiv_ratPrimitiveIdempotent]
  dsimp only; split_ifs <;> simp

/-- Orthogonality and idempotency of the family $\{e^G_o\}_{o \in [\Pi_n(G)]}$:
$e^G_{o_1} e^G_{o_2} = e^G_{o_1}$ if $o_1 = o_2$ and $0$ otherwise. -/
theorem ratPrimitiveIdempotent_mul_eq (o₁ o₂ : SliceOrbit n G) :
    ratPrimitiveIdempotent o₁ * ratPrimitiveIdempotent o₂ =
      @ite (ℚ ⊗[ℤ] SimplicialBurnside n G) (o₁ = o₂) (Classical.propDecidable _)
        (ratPrimitiveIdempotent o₁) 0 := by
  split_ifs with h
  · subst h; exact isIdempotentElem_iff.mp (isIdempotentElem_ratPrimitiveIdempotent o₁)
  · apply (ghostMapRatAlgEquiv n G).injective
    rw [map_mul, map_zero, ghostMapRatAlgEquiv_ratPrimitiveIdempotent,
      ghostMapRatAlgEquiv_ratPrimitiveIdempotent]
    ext o'
    by_cases h1 : o' = o₁ <;> by_cases h2 : o' = o₂ <;> simp_all

@[simp]
theorem ratPrimitiveIdempotent_mul_self (o : SliceOrbit n G) :
    ratPrimitiveIdempotent o * ratPrimitiveIdempotent o = ratPrimitiveIdempotent o :=
  isIdempotentElem_iff.mp (isIdempotentElem_ratPrimitiveIdempotent o)

/-- Distinct primitive idempotents are orthogonal: $e^G_{o_1} e^G_{o_2} = 0$ for
$o_1 \neq o_2$. -/
theorem ratPrimitiveIdempotent_mul_of_ne {o₁ o₂ : SliceOrbit n G} (h : o₁ ≠ o₂) :
    ratPrimitiveIdempotent o₁ * ratPrimitiveIdempotent o₂ = 0 := by
  classical
  rw [ratPrimitiveIdempotent_mul_eq, ite_eq_right_iff]
  exact fun heq ↦ (h heq).elim

/-- Completeness of the primitive idempotents: $\sum_{o \in [\Pi_n(G)]} e^G_o = 1$. -/
theorem sum_ratPrimitiveIdempotent :
    ∑ o : SliceOrbit n G, ratPrimitiveIdempotent o = 1 := by
  classical
  apply (ghostMapRatAlgEquiv n G).injective
  rw [map_sum, map_one]
  ext o'
  rw [Finset.sum_apply, Pi.one_apply]
  simp [ghostMapRatAlgEquiv_ratPrimitiveIdempotent]

/-- Expansion of any element $x \in \mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$ in the primitive
idempotent basis: $x = \sum_{o \in [\Pi_n(G)]} \mathbb{Q}\phi_o(x) e^G_o$. -/
theorem eq_sum_ratPrimitiveIdempotent (x : ℚ ⊗[ℤ] SimplicialBurnside n G) :
    x = ∑ o : SliceOrbit n G, simplexMarkOrbitRatAlgHom o x • ratPrimitiveIdempotent o := by
  classical
  apply (ghostMapRatAlgEquiv n G).injective
  rw [map_sum]
  ext o'
  rw [Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, ghostMapRatAlgEquiv_ratPrimitiveIdempotent, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_univ o')).elim),
    simplexMarkOrbitRatAlgHom_eq_ghostMapRatAlgEquiv_apply]

/-- Primitivity of $e^G_o$: any idempotent $u$ satisfying $u e^G_o = u$ equals $0$ or $e^G_o$. -/
theorem isPrimitive_ratPrimitiveIdempotent (o : SliceOrbit n G)
    {u : ℚ ⊗[ℤ] SimplicialBurnside n G} (hu : IsIdempotentElem u)
    (hle : u * ratPrimitiveIdempotent o = u) :
    u = 0 ∨ u = ratPrimitiveIdempotent o := by
  classical
  have hval : ∀ o', (ghostMapRatAlgEquiv n G u o') * (ghostMapRatAlgEquiv n G u o') =
      ghostMapRatAlgEquiv n G u o' := fun o' ↦ by
    have hm := congrFun (congrArg (ghostMapRatAlgEquiv n G) (isIdempotentElem_iff.mp hu)) o'
    simpa [map_mul] using hm
  have hzero : ∀ o' ≠ o, ghostMapRatAlgEquiv n G u o' = 0 := fun o' hne ↦ by
    have hm := congrFun (congrArg (ghostMapRatAlgEquiv n G) hle) o'
    rw [map_mul, ghostMapRatAlgEquiv_ratPrimitiveIdempotent, Pi.mul_apply,
      ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero] at hm
    exact hm.symm
  have hcase : ghostMapRatAlgEquiv n G u o = 0 ∨ ghostMapRatAlgEquiv n G u o = 1 := by
    have ho := hval o
    have hfac : ghostMapRatAlgEquiv n G u o * (ghostMapRatAlgEquiv n G u o - 1) = 0 := by
      rw [mul_sub, mul_one, ho, sub_self]
    exact (mul_eq_zero.mp hfac).imp id sub_eq_zero.mp
  rcases hcase with h0 | h1
  · left; apply (ghostMapRatAlgEquiv n G).injective; rw [map_zero]; ext o'
    by_cases hco : o' = o
    · subst hco; exact h0
    · exact hzero o' hco
  · right; apply (ghostMapRatAlgEquiv n G).injective
    rw [ghostMapRatAlgEquiv_ratPrimitiveIdempotent]; ext o'
    by_cases hco : o' = o
    · subst hco; simpa using h1
    · simp [hzero o' hco, hco]

/-- If $e^G_o = u + v$ for orthogonal idempotents $u, v$, then $u = 0$ or $v = 0$. -/
theorem eq_zero_or_eq_zero_of_ratPrimitiveIdempotent_eq_add {o : SliceOrbit n G}
    {u v : ℚ ⊗[ℤ] SimplicialBurnside n G} (hu : IsIdempotentElem u) (_hv : IsIdempotentElem v)
    (huv : u * v = 0) (hadd : ratPrimitiveIdempotent o = u + v) : u = 0 ∨ v = 0 := by
  have hle : u * ratPrimitiveIdempotent o = u := by
    rw [hadd, mul_add, isIdempotentElem_iff.mp hu, huv, add_zero]
  rcases isPrimitive_ratPrimitiveIdempotent o hu hle with rfl | hueq
  · exact Or.inl rfl
  · right; calc
      v = u + v - u := (add_sub_cancel_left u v).symm
      _ = ratPrimitiveIdempotent o - ratPrimitiveIdempotent o := by rw [← hadd, hueq]
      _ = 0 := sub_self _

/-- Every nonzero primitive idempotent of $\mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$ equals
$e^G_o$ for a unique slice orbit $o \in [\Pi_n(G)]$. -/
theorem existsUnique_eq_ratPrimitiveIdempotent_of_isPrimitive
    {u : ℚ ⊗[ℤ] SimplicialBurnside n G} (hu : IsIdempotentElem u) (hne : u ≠ 0)
    (hprim : ∀ v : ℚ ⊗[ℤ] SimplicialBurnside n G,
      IsIdempotentElem v → v * u = v → v = 0 ∨ v = u) :
    ∃! o : SliceOrbit n G, u = ratPrimitiveIdempotent o := by
  classical
  have hf_ne : ghostMapRatAlgEquiv n G u ≠ 0 := fun h0 ↦ hne <| by
    apply (ghostMapRatAlgEquiv n G).injective; rw [h0, map_zero]
  obtain ⟨o, ho_ne⟩ := Function.ne_iff.mp hf_ne
  have ho_one : ghostMapRatAlgEquiv n G u o = 1 := by
    have hsq := congrFun (congrArg (ghostMapRatAlgEquiv n G) (isIdempotentElem_iff.mp hu)) o
    rw [map_mul, Pi.mul_apply] at hsq
    have hfac : ghostMapRatAlgEquiv n G u o * (ghostMapRatAlgEquiv n G u o - 1) = 0 := by
      rw [mul_sub, mul_one, hsq, sub_self]
    exact (mul_eq_zero.mp hfac).elim (fun h0 ↦ (ho_ne h0).elim) sub_eq_zero.mp
  have hmul : ratPrimitiveIdempotent o * u = ratPrimitiveIdempotent o := by
    apply (ghostMapRatAlgEquiv n G).injective
    rw [map_mul, ghostMapRatAlgEquiv_ratPrimitiveIdempotent]
    ext o'
    by_cases hco : o' = o
    · subst hco; simp [ho_one]
    · simp [hco]
  have hueq : u = ratPrimitiveIdempotent o :=
    ((hprim (ratPrimitiveIdempotent o)
      (isIdempotentElem_ratPrimitiveIdempotent o) hmul).resolve_left
      (ratPrimitiveIdempotent_ne_zero o)).symm
  refine ⟨o, hueq, fun o' ho' ↦ ?_⟩
  have h1 := congrArg (simplexMarkOrbitRatAlgHom o) (hueq.symm.trans ho')
  rw [simplexMarkOrbitRatAlgHom_ratPrimitiveIdempotent_self,
    simplexMarkOrbitRatAlgHom_ratPrimitiveIdempotent] at h1
  by_contra hne'
  rw [ite_eq_right_iff.mpr (fun heq ↦ (hne' heq.symm).elim)] at h1
  exact one_ne_zero h1

end PrimitiveIdempotents

/-- The primitive idempotents $\{e^G_o\}_{o \in [\Pi_n(G)]}$ form a $\mathbb{Q}$-basis of
$\mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$. -/
noncomputable def ratPrimitiveIdempotentBasis (n : ℕ) (G : Type u) [Group G] [Finite G] :
    Module.Basis (SliceOrbit n G) ℚ (ℚ ⊗[ℤ] SimplicialBurnside n G) :=
  (Pi.basisFun ℚ (SliceOrbit n G)).map (ghostMapRatAlgEquiv n G).symm.toLinearEquiv

section PrimitiveIdempotentBasis

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

@[simp]
theorem ratPrimitiveIdempotentBasis_apply (o : SliceOrbit n G) :
    ratPrimitiveIdempotentBasis n G o = ratPrimitiveIdempotent o := by
  classical
  change (ghostMapRatAlgEquiv n G).symm (Pi.basisFun ℚ (SliceOrbit n G) o) = _
  rw [Pi.basisFun_apply, ratPrimitiveIdempotent_def]
  congr 1; ext o'; simp [Pi.single_apply]

@[simp]
theorem ratPrimitiveIdempotentBasis_repr (x : ℚ ⊗[ℤ] SimplicialBurnside n G)
    (o : SliceOrbit n G) :
    (ratPrimitiveIdempotentBasis n G).repr x o = simplexMarkOrbitRatAlgHom o x := by
  change (Pi.basisFun ℚ (SliceOrbit n G)).repr (ghostMapRatAlgEquiv n G x) o = _
  rw [Pi.basisFun_repr, simplexMarkOrbitRatAlgHom_eq_ghostMapRatAlgEquiv_apply]

/-- The primitive idempotents $\{e^G_o\}_{o \in [\Pi_n(G)]}$ are $\mathbb{Q}$-linearly
independent in $\mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$. -/
theorem linearIndependent_ratPrimitiveIdempotent :
    LinearIndependent ℚ (ratPrimitiveIdempotent (n := n) (G := G)) := by
  simpa only [← funext ratPrimitiveIdempotentBasis_apply] using
    (ratPrimitiveIdempotentBasis n G).linearIndependent

/-- The primitive idempotents span $\mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$ over $\mathbb{Q}$. -/
theorem span_ratPrimitiveIdempotent_eq_top :
    Submodule.span ℚ (Set.range (ratPrimitiveIdempotent (n := n) (G := G))) = ⊤ := by
  simpa only [← funext ratPrimitiveIdempotentBasis_apply] using
    (ratPrimitiveIdempotentBasis n G).span_eq

/-- Existence of a $\mathbb{Q}$-basis of $\mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$ consisting of
the primitive idempotents $e^G_o$. -/
theorem exists_ratPrimitiveIdempotent_basis :
    ∃ b : Module.Basis (SliceOrbit n G) ℚ (ℚ ⊗[ℤ] SimplicialBurnside n G),
      ∀ o : SliceOrbit n G, b o = ratPrimitiveIdempotent o :=
  ⟨ratPrimitiveIdempotentBasis n G, ratPrimitiveIdempotentBasis_apply⟩

end PrimitiveIdempotentBasis

/-! ### Gluck–Yoshida–Bouc explicit Möbius formula (Proposition 4.1) -/

section MobiusFormula

variable {n : ℕ} {G : Type u} [Group G]

private lemma quotientGroup_out_mul_eq {H : Subgroup G} (q : G ⧸ H) {t : G} (ht : t ∈ H) :
    ((q.out * t : G) : G ⧸ H) = q :=
  (QuotientGroup.eq.mpr (by simpa [mul_assoc] using H.inv_mem ht)).trans (Quotient.out_eq q)

private lemma card_conj_eq_sliceNormalizer_of_isConjSlice {S K : Slice n G} (h : IsConjSlice S K) :
    Nat.card { g : G // g • S = K } = Nat.card (sliceNormalizer S) := by
  obtain ⟨g₀, rfl⟩ := isConjSlice_iff.mp h
  refine Nat.card_congr
    { toFun := fun ⟨g, hg⟩ ↦ ⟨g₀⁻¹ * g, by
        rw [sliceNormalizer_def, MulAction.mem_stabilizer_iff, mul_smul, hg, inv_smul_smul]⟩
      invFun := fun ⟨h, hh⟩ ↦ ⟨g₀ * h, by
        have hh' : h • S = S :=
          MulAction.mem_stabilizer_iff.mp (by rw [← sliceNormalizer_def]; exact hh)
        rw [mul_smul, hh']⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (mul_inv_cancel_left g₀ g)
      right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (inv_mul_cancel_left g₀ h) }

private lemma card_conj_eq_zero_of_not_isConjSlice {S K : Slice n G} (h : ¬ IsConjSlice S K) :
    Nat.card { g : G // g • S = K } = 0 := by
  have : IsEmpty { g : G // g • S = K } := ⟨fun ⟨g, hg⟩ ↦ h (isConjSlice_iff.mpr ⟨g, hg⟩)⟩
  exact Nat.card_of_isEmpty

variable [Finite G]

private lemma sliceNormalizer_card_pos (S : Slice n G) : 0 < Nat.card (sliceNormalizer S) :=
  @Nat.card_pos _ ⟨1⟩ Subtype.finite

private lemma card_bot_mul_simplexMark_quotientSimplex (K T : Slice n G) :
    Nat.card (T 0) * simplexMark K (quotientSimplex T) = Nat.card { g : G // K ≤ g • T } := by
  rw [simplexMark_quotientSimplex_eq_card_forall, mul_comm, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun ⟨⟨q, hq⟩, ⟨t, ht⟩⟩ ↦ ⟨q.out * t, hq (q.out * t) (quotientGroup_out_mul_eq q ht)⟩
      invFun := fun ⟨g, hg⟩ ↦
        let q : G ⧸ T 0 := (g : G ⧸ T 0)
        have hq : ∀ g' : G, (g' : G ⧸ T 0) = q → K ≤ g' • T := fun g' hg' ↦ by
          have hmem : g⁻¹ * g' ∈ T 0 := QuotientGroup.eq.mp hg'.symm
          calc
            K ≤ g • T := hg
            _ = g • ((g⁻¹ * g') • T) := by rw [smul_slice_eq_self_of_mem_bot hmem]
            _ = g' • T := by simp [← mul_smul]
        (⟨q, hq⟩, ⟨q.out⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq q)⟩)
      left_inv := by
        rintro ⟨⟨q, hq⟩, ⟨t, ht⟩⟩
        have hcos := quotientGroup_out_mul_eq q ht
        ext <;> simp [hcos]
      right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (mul_inv_cancel_left _ g) }

/-- Gluck–Yoshida–Bouc explicit Möbius formula for the primitive idempotent
$e^G_{\bar{\mathcal{S}}} \in \mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$ on the poset
$(\Pi_n(G), \preceq)$:
$$e^G_{\bar{\mathcal{S}}} = \frac{1}{|N_G(\bar{\mathcal{S}})|}
\sum_{\bar{\mathcal{T}} \preceq \bar{\mathcal{S}}} |T_0| \,
\mu_{\Pi}(\bar{\mathcal{T}}, \bar{\mathcal{S}}) \, (1 \otimes \langle \bar{\mathcal{T}}
\rangle_G).$$ -/
theorem ratPrimitiveIdempotent_eq_mobius_sum [DecidableEq (Slice n G)] (S : Slice n G) :
    ratPrimitiveIdempotent (SliceOrbit.mk S) =
      ((Nat.card (sliceNormalizer S) : ℚ)⁻¹) •
        ∑ T ∈ Finset.Iic S,
          ((Nat.card (T 0) : ℚ) *
            ((IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Slice n G)) T S : ℚ)) •
              ((1 : ℚ) ⊗ₜ[ℤ] sliceGen T) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let rhs : ℚ ⊗[ℤ] SimplicialBurnside n G :=
    ((Nat.card (sliceNormalizer S) : ℚ)⁻¹) •
      ∑ T ∈ Finset.Iic S,
        ((Nat.card (T 0) : ℚ) *
          ((IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Slice n G)) T S : ℚ)) •
            ((1 : ℚ) ⊗ₜ[ℤ] sliceGen T)
  apply (ghostMapRatAlgEquiv n G).injective
  ext o
  induction o using SliceOrbit.ind with | _ K =>
  rw [← simplexMarkOrbitRatAlgHom_eq_ghostMapRatAlgEquiv_apply,
    ← simplexMarkOrbitRatAlgHom_eq_ghostMapRatAlgEquiv_apply]
  change simplexMarkOrbitRatAlgHom (SliceOrbit.mk K) (ratPrimitiveIdempotent (SliceOrbit.mk S)) =
    simplexMarkOrbitRatAlgHom (SliceOrbit.mk K) rhs
  have hrhs :
      simplexMarkOrbitRatAlgHom (SliceOrbit.mk K) rhs =
        ((Nat.card (sliceNormalizer S) : ℚ)⁻¹) *
          ∑ T ∈ Finset.Iic S,
            ((IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Slice n G)) T S : ℚ) *
              ((Nat.card (T 0) * simplexMark K (quotientSimplex T) : ℕ) : ℚ) := by
    simp only [rhs, map_smul, map_sum, smul_eq_mul, Nat.cast_mul]; congr 1
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [simplexMarkOrbitRatAlgHom_tmul, one_mul, simplexMarkOrbitRingHom_mk,
      simplexMarkRingHom_sliceGen, Int.cast_natCast]; ring
  have hsum :
      (∑ T ∈ Finset.Iic S,
        ((IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Slice n G)) T S : ℚ) *
          ((Nat.card (T 0) * simplexMark K (quotientSimplex T) : ℕ) : ℚ)) =
        (Nat.card { g : G // g • S = K } : ℚ) := by
    have hcard : ∀ T : Slice n G,
        ((Nat.card (T 0) * simplexMark K (quotientSimplex T) : ℕ) : ℚ) =
          ∑ g : G, if g⁻¹ • K ≤ T then (1 : ℚ) else 0 := fun T ↦ by
      rw [card_bot_mul_simplexMark_quotientSimplex, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hle : K ≤ g • T ↔ g⁻¹ • K ≤ T := by
        rw [← smul_slice_le_smul_slice_iff g⁻¹, inv_smul_smul]
      simp [hle]
    simp_rw [hcard, Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ g : G,
        (∑ T ∈ Finset.Iic S,
          ((IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Slice n G)) T S : ℚ) *
            if g⁻¹ • K ≤ T then 1 else 0) =
          if g • S = K then (1 : ℚ) else 0 := fun g ↦ by
      have hsub :
          (∑ T ∈ Finset.Iic S,
            ((IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Slice n G)) T S : ℚ) *
              if g⁻¹ • K ≤ T then 1 else 0) =
            ((∑ T ∈ Finset.Icc (g⁻¹ • K) S,
              (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Slice n G)) T S : ℤ) : ℚ) := by
        simp_rw [mul_ite, mul_one, mul_zero]; rw [Int.cast_sum, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext T; simp [Finset.mem_filter, and_comm]) fun _ _ ↦ rfl
      rw [hsub, IncidenceAlgebra.sum_Icc_mu_left (g⁻¹ • K) S]
      have heq : g⁻¹ • K = S ↔ g • S = K :=
        ⟨fun h ↦ by rw [← h, smul_inv_smul], fun h ↦ by rw [← h, inv_smul_smul]⟩
      split_ifs with h1 h2 h2
      · simp
      · exact (h2 (heq.mp h1)).elim
      · exact (h1 (heq.mpr h2)).elim
      · simp
    simp_rw [hinner]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun g _ ↦ by split_ifs <;> simp
  rw [hrhs, hsum, simplexMarkOrbitRatAlgHom_ratPrimitiveIdempotent]
  have hpos : (Nat.card (sliceNormalizer S) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sliceNormalizer_card_pos S).ne'
  by_cases hconj : SliceOrbit.mk K = SliceOrbit.mk S
  · have hc : IsConjSlice S K := isConjSlice_symm (SliceOrbit.mk_eq_mk_iff.mp hconj)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hconj).elim),
      card_conj_eq_sliceNormalizer_of_isConjSlice hc, inv_mul_cancel₀ hpos]
  · have hnc : ¬ IsConjSlice S K := fun h ↦
      hconj (SliceOrbit.mk_eq_mk_iff.mpr (isConjSlice_symm h))
    rw [ite_eq_right_iff.mpr (fun h ↦ (hconj h).elim),
      card_conj_eq_zero_of_not_isConjSlice hnc, Nat.cast_zero, mul_zero]

/-- Explicit Möbius formula for `sliceRatIdempotent S` on $(\Pi_n(G), \preceq)$. -/
theorem sliceRatIdempotent_eq_mobius_sum [DecidableEq (Slice n G)] (S : Slice n G) :
    sliceRatIdempotent S =
      ((Nat.card (sliceNormalizer S) : ℚ)⁻¹) •
        ∑ T ∈ Finset.Iic S,
          ((Nat.card (T 0) : ℚ) *
            ((IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Slice n G)) T S : ℚ)) •
              ((1 : ℚ) ⊗ₜ[ℤ] sliceGen T) :=
  ratPrimitiveIdempotent_eq_mobius_sum S

end MobiusFormula

/-! ### Characterization of $e^G_o$ (Proposition 4.2) -/

section Characterization

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

/-- Multiplicative eigenproperty of $e^G_o$: for every
$x \in \mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$, $x e^G_o = \mathbb{Q}\phi_o(x) e^G_o$. -/
theorem mul_ratPrimitiveIdempotent_eq (o : SliceOrbit n G)
    (x : ℚ ⊗[ℤ] SimplicialBurnside n G) :
    x * ratPrimitiveIdempotent o =
      simplexMarkOrbitRatAlgHom o x • ratPrimitiveIdempotent o := by
  classical
  conv_lhs => rw [eq_sum_ratPrimitiveIdempotent x, Finset.sum_mul]
  rw [Finset.sum_eq_single o]
  · rw [smul_mul_assoc, ratPrimitiveIdempotent_mul_self]
  · intro o' _ hne; rw [smul_mul_assoc, ratPrimitiveIdempotent_mul_of_ne hne, smul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ o)).elim

/-- Converse characterization of rational multiples of $e^G_o$: if
$x y = \mathbb{Q}\phi_o(x) y$ for all $x \in \mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$, then $y$
is a rational multiple of $e^G_o$. -/
theorem eq_smul_ratPrimitiveIdempotent_of_forall_mul {o : SliceOrbit n G}
    {y : ℚ ⊗[ℤ] SimplicialBurnside n G}
    (h : ∀ x : ℚ ⊗[ℤ] SimplicialBurnside n G, x * y = simplexMarkOrbitRatAlgHom o x • y) :
    ∃ q : ℚ, y = q • ratPrimitiveIdempotent o := by
  refine ⟨simplexMarkOrbitRatAlgHom o y, ?_⟩
  have hself := h (ratPrimitiveIdempotent o)
  rw [simplexMarkOrbitRatAlgHom_ratPrimitiveIdempotent_self, one_smul] at hself
  calc
    y = ratPrimitiveIdempotent o * y := hself.symm
    _ = y * ratPrimitiveIdempotent o := mul_comm _ _
    _ = simplexMarkOrbitRatAlgHom o y • ratPrimitiveIdempotent o :=
      mul_ratPrimitiveIdempotent_eq o y

/-- Equivalent characterization of rational multiples of $e^G_o$:
$y \in \mathbb{Q} e^G_o$ if and only if $x y = \mathbb{Q}\phi_o(x) y$ for all
$x \in \mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$. -/
theorem mul_ratPrimitiveIdempotent_iff (o : SliceOrbit n G)
    (y : ℚ ⊗[ℤ] SimplicialBurnside n G) :
    (∀ x : ℚ ⊗[ℤ] SimplicialBurnside n G, x * y = simplexMarkOrbitRatAlgHom o x • y) ↔
      ∃ q : ℚ, y = q • ratPrimitiveIdempotent o := by
  refine ⟨eq_smul_ratPrimitiveIdempotent_of_forall_mul, ?_⟩
  rintro ⟨q, rfl⟩ x
  rw [mul_smul_comm, mul_ratPrimitiveIdempotent_eq, smul_comm]

/-- Uniqueness of $e^G_o$ among nonzero idempotents: if $e$ is a nonzero idempotent satisfying
$x e = \mathbb{Q}\phi_o(x) e$ for all $x \in \mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$, then
$e = e^G_o$. -/
theorem ratPrimitiveIdempotent_unique_of_isIdempotentElem
    {o : SliceOrbit n G} {e : ℚ ⊗[ℤ] SimplicialBurnside n G} (he : IsIdempotentElem e)
    (hne : e ≠ 0)
    (h : ∀ x : ℚ ⊗[ℤ] SimplicialBurnside n G, x * e = simplexMarkOrbitRatAlgHom o x • e) :
    e = ratPrimitiveIdempotent o := by
  obtain ⟨q, rfl⟩ := eq_smul_ratPrimitiveIdempotent_of_forall_mul h
  have hq0 : q ≠ 0 := by rintro rfl; exact hne (zero_smul ℚ _)
  have hsq : (q * q) • ratPrimitiveIdempotent o = q • ratPrimitiveIdempotent o := by
    have hmul := isIdempotentElem_iff.mp he
    simpa [smul_mul_assoc, mul_smul_comm, smul_smul, ratPrimitiveIdempotent_mul_self] using hmul
  have hval := congrArg (simplexMarkOrbitRatAlgHom o) hsq
  simp only [map_smul, simplexMarkOrbitRatAlgHom_ratPrimitiveIdempotent_self, smul_eq_mul,
    mul_one] at hval
  have hqone : q = 1 := mul_left_cancel₀ hq0 (by rw [hval, mul_one])
  rw [hqone, one_smul]

end Characterization

/-! ### Interleaved subgroup-lattice Möbius formula (Corollary 4.4(2)) -/

section InterleavedMobiusFormula

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

/-- Interleaved subgroup-lattice Möbius formula for the primitive idempotent
$e^G_{\bar{\mathcal{S}}} \in \mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$:
$$e^G_{\bar{\mathcal{S}}} = \frac{1}{|N_G(\bar{\mathcal{S}})|}
\sum_{T_0 \le S_0 \le \dots \le T_n \le S_n} |T_0| \, \mu(T_0, S_0) \cdots \mu(T_n, S_n) \,
(1 \otimes \langle \bar{\mathcal{T}} \rangle_G),$$
where $\mu$ is the Möbius function of the subgroup lattice of $G$. -/
theorem ratPrimitiveIdempotent_eq_interleaved_mobius_sum
    [DecidableEq (Subgroup G)] (S : Slice n G) :
    ratPrimitiveIdempotent (SliceOrbit.mk S) =
      ((Nat.card (sliceNormalizer S) : ℚ)⁻¹) •
        ∑ T ∈ Finset.univ.filter (fun T : Slice n G ↦ IsInterleavedChain T S),
          ((Nat.card (T 0) : ℚ) *
            (∏ i : Fin (n + 1),
              ((IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Subgroup G)) (T i) (S i) : ℚ))) •
            ((1 : ℚ) ⊗ₜ[ℤ] sliceGen T) := by
  let _ : DecidableEq (Slice n G) := Classical.decEq (Slice n G)
  rw [ratPrimitiveIdempotent_eq_mobius_sum S]
  congr 1; symm
  refine Finset.sum_subset_zero_on_sdiff (fun T hT ↦ ?_) (fun T hT ↦ ?_) (fun T hT ↦ ?_)
  · exact Finset.mem_Iic.mpr (Finset.mem_filter.mp hT).2.le
  · rw [Finset.mem_sdiff, Finset.mem_filter] at hT
    have hnot : ¬ IsInterleavedChain T S := fun hinter ↦ hT.2 ⟨Finset.mem_univ T, hinter⟩
    rw [mu_slice_eq_zero_of_not_isInterleavedChain hnot, Int.cast_zero, mul_zero, zero_smul]
  · rw [mu_slice_eq_prod_of_isInterleavedChain (Finset.mem_filter.mp hT).2, Int.cast_prod]

/-- Interleaved subgroup-lattice Möbius formula for `sliceRatIdempotent S`. -/
theorem sliceRatIdempotent_eq_interleaved_mobius_sum
    [DecidableEq (Subgroup G)] (S : Slice n G) :
    sliceRatIdempotent S =
      ((Nat.card (sliceNormalizer S) : ℚ)⁻¹) •
        ∑ T ∈ Finset.univ.filter (fun T : Slice n G ↦ IsInterleavedChain T S),
          ((Nat.card (T 0) : ℚ) *
            (∏ i : Fin (n + 1),
              ((IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Subgroup G)) (T i) (S i) : ℚ))) •
            ((1 : ℚ) ⊗ₜ[ℤ] sliceGen T) :=
  ratPrimitiveIdempotent_eq_interleaved_mobius_sum S

/-- Classical Gluck–Yoshida formula at $n = 0$: for a $0$-slice $S : \Pi_0(G)$,
$$e^G_S = \frac{1}{|N_G(S_0)|} \sum_{T_0 \le S_0} |T_0| \, \mu(T_0, S_0) \,
(1 \otimes \langle \mathrm{const}(T_0) \rangle_G).$$ -/
theorem ratPrimitiveIdempotent_zero_eq_mobius_sum
    [DecidableEq (Subgroup G)] (S : Slice 0 G) :
    ratPrimitiveIdempotent (SliceOrbit.mk S) =
      ((Nat.card (Subgroup.normalizer (S 0 : Set G)) : ℚ)⁻¹) •
        ∑ H ∈ Finset.Iic (S 0),
          ((Nat.card H : ℚ) *
            ((IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Subgroup G)) H (S 0) : ℚ)) •
              ((1 : ℚ) ⊗ₜ[ℤ] sliceGen (OrderHom.const (Fin 1) H)) := by
  have hnorm : sliceNormalizer S = Subgroup.normalizer (S 0 : Set G) := by
    ext g; rw [mem_sliceNormalizer_iff, Fin.forall_fin_one]
  rw [ratPrimitiveIdempotent_eq_interleaved_mobius_sum S, hnorm]
  congr 1
  refine Finset.sum_bij (fun T _ ↦ T 0) ?_ ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_Iic.mpr (isInterleavedChain_zero_iff.mp (Finset.mem_filter.mp hT).2)
  · intro T₁ _ T₂ _ h0; exact DFunLike.ext _ _ (Fin.forall_fin_one.mpr h0)
  · intro H hH
    exact ⟨OrderHom.const (Fin 1) H, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, isInterleavedChain_zero_iff.mpr (Finset.mem_Iic.mp hH)⟩, rfl⟩
  · intro T _
    have hT : T = OrderHom.const (Fin 1) (T 0) := DFunLike.ext _ _ (Fin.forall_fin_one.mpr rfl)
    rw [Fin.prod_univ_one]; conv_rhs => rw [← hT]

end InterleavedMobiusFormula

end Papers.arxiv_2109_12620
