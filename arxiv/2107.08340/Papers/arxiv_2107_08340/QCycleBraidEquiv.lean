module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_08340.QCycleCoalgebra

/-!
# Equivalence Between Braid Solutions and Regular $q$-Cycle Coalgebras

Formalizes $q$-magma and $q$-cycle coalgebra isomorphisms (`arXiv:2107.08340v1`, Remark 2.5), the
bijection between bijective left non-degenerate set-theoretic type braid solutions and regular
cocommutative $q$-cycle coalgebras (Theorem 1.5), and involutive solutions (Remark 1.7).

## Main declarations

* `QCycleIso`: isomorphisms of $q$-magma / $q$-cycle coalgebras and structure transport (Rem. 2.5).
* `isQCycleCoalgebra_of_braidSolution`, `qCycleLeftAct`, `qCycleBraidSol`,
  `bijective_qCycleBraidSol`, `isLeftNondegenerate_qCycleBraidSol`, `leftNondegenP_qCycleBraidSol`,
  `leftNondegenD_qCycleBraidSol`, `isSetTheoreticBraidSolution_qCycleBraidSol_iff`,
  `IsQCycleCoalgebra.qCycleBraidSol_spec`: equivalence with braid solutions (Thm. 1.5).
* `involutive_qCycleBraidSol_iff`, `isCycleCoalgebra_iff_involutive`: involutivity iff $p = d$
  (Rem. 1.7), and `isCycleCoalgebra_fstCoalgHom` (non-vacuity).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_08340

open scoped TensorProduct Coalgebra

/-! ### 1. Isomorphisms of $q$-Magma and $q$-Cycle Coalgebras -/

section QCycleIsomorphisms

variable {K C C' C'' : Type*} [CommRing K]
  [AddCommGroup C] [Module K C] [Coalgebra K C]
  [AddCommGroup C'] [Module K C'] [Coalgebra K C']
  [AddCommGroup C''] [Module K C''] [Coalgebra K C'']

/-- Remark 2.5: isomorphism of $q$-magma / $q$-cycle coalgebras $(C, p, d) \simeq (C', p', d')$. -/
@[ext] structure QCycleIso (p d : C ⊗[K] C →ₗc[K] C) (p' d' : C' ⊗[K] C' →ₗc[K] C') where
  /-- Underlying coalgebra equivalence. -/
  equiv : C ≃ₗc[K] C'
  /-- Compatibility with $p$. -/
  map_p : equiv.toCoalgHom.comp p =
    p'.comp (Coalgebra.TensorProduct.map equiv.toCoalgHom equiv.toCoalgHom)
  /-- Compatibility with $d$. -/
  map_d : equiv.toCoalgHom.comp d =
    d'.comp (Coalgebra.TensorProduct.map equiv.toCoalgHom equiv.toCoalgHom)

namespace QCycleIso

@[simp, grind =] theorem map_p_tmul {p d : C ⊗[K] C →ₗc[K] C} {p' d' : C' ⊗[K] C' →ₗc[K] C'}
    (e : QCycleIso p d p' d') (a b : C) :
    e.equiv (p (a ⊗ₜ[K] b)) = p' (e.equiv a ⊗ₜ[K] e.equiv b) :=
  CoalgHom.congr_fun e.map_p (a ⊗ₜ[K] b)

@[simp, grind =] theorem map_d_tmul {p d : C ⊗[K] C →ₗc[K] C} {p' d' : C' ⊗[K] C' →ₗc[K] C'}
    (e : QCycleIso p d p' d') (a b : C) :
    e.equiv (d (a ⊗ₜ[K] b)) = d' (e.equiv a ⊗ₜ[K] e.equiv b) :=
  CoalgHom.congr_fun e.map_d (a ⊗ₜ[K] b)

/-- Identity $q$-magma coalgebra isomorphism. -/
noncomputable def refl (p d : C ⊗[K] C →ₗc[K] C) : QCycleIso p d p d where
  equiv := CoalgEquiv.refl K C
  map_p := by apply CoalgHom.linearMapOfClass_injective; ext a b; simp
  map_d := by apply CoalgHom.linearMapOfClass_injective; ext a b; simp

/-- Inverse $q$-magma coalgebra isomorphism. -/
noncomputable def symm {p d : C ⊗[K] C →ₗc[K] C} {p' d' : C' ⊗[K] C' →ₗc[K] C'}
    (e : QCycleIso p d p' d') : QCycleIso p' d' p d where
  equiv := e.equiv.symm
  map_p := by
    apply CoalgHom.linearMapOfClass_injective; ext a' b'; apply e.equiv.toEquiv.injective; simp
  map_d := by
    apply CoalgHom.linearMapOfClass_injective; ext a' b'; apply e.equiv.toEquiv.injective; simp

/-- Composition of $q$-magma coalgebra isomorphisms. -/
noncomputable def trans {p d : C ⊗[K] C →ₗc[K] C} {p' d' : C' ⊗[K] C' →ₗc[K] C'}
    {p'' d'' : C'' ⊗[K] C'' →ₗc[K] C''}
    (e₁ : QCycleIso p d p' d') (e₂ : QCycleIso p' d' p'' d'') : QCycleIso p d p'' d'' where
  equiv := e₁.equiv.trans e₂.equiv
  map_p := by apply CoalgHom.linearMapOfClass_injective; ext a b; simp
  map_d := by apply CoalgHom.linearMapOfClass_injective; ext a b; simp

private lemma conj_galois {e : C ≃ₗc[K] C'} {m : C ⊗[K] C →ₗc[K] C} {m' : C' ⊗[K] C' →ₗc[K] C'}
    (hm : e.toCoalgHom.comp m = m'.comp (Coalgebra.TensorProduct.map e.toCoalgHom e.toCoalgHom)) :
    (TensorProduct.congr e.toLinearEquiv e.toLinearEquiv).toLinearMap ∘ₗ galoisMapP m.toLinearMap =
      galoisMapP m'.toLinearMap ∘ₗ
        (TensorProduct.congr e.toLinearEquiv e.toLinearEquiv).toLinearMap ∧
    (TensorProduct.congr e.toLinearEquiv e.toLinearEquiv).toLinearMap ∘ₗ galoisMapD m.toLinearMap =
      galoisMapD m'.toLinearMap ∘ₗ
        (TensorProduct.congr e.toLinearEquiv e.toLinearEquiv).toLinearMap := by
  refine ⟨TensorProduct.ext' fun a b ↦ ?_, TensorProduct.ext' fun a b ↦ ?_⟩
  · let rb := ℛ K b
    change (TensorProduct.congr e.toLinearEquiv e.toLinearEquiv)
        (galoisMapP m.toLinearMap (a ⊗ₜ[K] b)) =
      galoisMapP m'.toLinearMap (e.toCoalgHom a ⊗ₜ[K] e.toCoalgHom b)
    rw [galoisMapP_tmul_repr m.toLinearMap a rb,
      galoisMapP_tmul_repr m'.toLinearMap (e.toCoalgHom a) (rb.induced e.toCoalgHom), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmi := CoalgHom.congr_fun hm (a ⊗ₜ[K] rb.left i)
    simpa only [TensorProduct.congr_tmul, CoalgHom.comp_apply, Coalgebra.TensorProduct.map_tmul,
      CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass, CoalgEquiv.coe_toLinearEquiv,
      CoalgEquiv.toCoalgHom_eq_ofClass, CoalgEquiv.coe_coalgHomOfClass,
      Coalgebra.Repr.induced_left, Coalgebra.Repr.induced_right, Function.comp_apply] using
      congr(($hmi) ⊗ₜ[K] e.toCoalgHom (rb.right i))
  · let rb := ℛ K b
    change (TensorProduct.congr e.toLinearEquiv e.toLinearEquiv)
        (galoisMapD m.toLinearMap (a ⊗ₜ[K] b)) =
      galoisMapD m'.toLinearMap (e.toCoalgHom a ⊗ₜ[K] e.toCoalgHom b)
    rw [galoisMapD_tmul_repr m.toLinearMap a rb,
      galoisMapD_tmul_repr m'.toLinearMap (e.toCoalgHom a) (rb.induced e.toCoalgHom), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmi := CoalgHom.congr_fun hm (a ⊗ₜ[K] rb.right i)
    simpa only [TensorProduct.congr_tmul, CoalgHom.comp_apply, Coalgebra.TensorProduct.map_tmul,
      CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass, CoalgEquiv.coe_toLinearEquiv,
      CoalgEquiv.toCoalgHom_eq_ofClass, CoalgEquiv.coe_coalgHomOfClass,
      Coalgebra.Repr.induced_left, Coalgebra.Repr.induced_right, Function.comp_apply] using
      congr(($hmi) ⊗ₜ[K] e.toCoalgHom (rb.left i))

private lemma conj_ternary {e : C ≃ₗc[K] C'} {m₁ m₂ m₃ : C ⊗[K] C →ₗc[K] C}
    {m₁' m₂' m₃' : C' ⊗[K] C' →ₗc[K] C'}
    (h₁ : e.toCoalgHom.comp m₁ = m₁'.comp (Coalgebra.TensorProduct.map e.toCoalgHom e.toCoalgHom))
    (h₂ : e.toCoalgHom.comp m₂ = m₂'.comp (Coalgebra.TensorProduct.map e.toCoalgHom e.toCoalgHom))
    (h₃ : e.toCoalgHom.comp m₃ = m₃'.comp (Coalgebra.TensorProduct.map e.toCoalgHom e.toCoalgHom))
    (a b c : C) :
    e (sweedlerTernaryLHS m₁.toLinearMap m₂.toLinearMap m₃.toLinearMap ((a ⊗ₜ[K] b) ⊗ₜ[K] c)) =
        sweedlerTernaryLHS m₁'.toLinearMap m₂'.toLinearMap m₃'.toLinearMap
          ((e a ⊗ₜ[K] e b) ⊗ₜ[K] e c) ∧
      e (sweedlerTernaryRHS m₁.toLinearMap m₂.toLinearMap m₃.toLinearMap ((a ⊗ₜ[K] b) ⊗ₜ[K] c)) =
        sweedlerTernaryRHS m₁'.toLinearMap m₂'.toLinearMap m₃'.toLinearMap
          ((e a ⊗ₜ[K] e b) ⊗ₜ[K] e c) := by
  let rb := ℛ K b; let rc := ℛ K c
  constructor
  · change e.toCoalgHom _ =
      sweedlerTernaryLHS _ _ _ ((e.toCoalgHom a ⊗ₜ[K] e.toCoalgHom b) ⊗ₜ[K] e.toCoalgHom c)
    rw [sweedlerTernaryLHS_tmul_repr _ _ _ a c rb,
      sweedlerTernaryLHS_tmul_repr _ _ _ (e.toCoalgHom a) (e.toCoalgHom c)
        (rb.induced e.toCoalgHom), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm₂ := CoalgHom.congr_fun h₂ (m₁ (a ⊗ₜ[K] rb.left i) ⊗ₜ[K] m₃ (c ⊗ₜ[K] rb.right i))
    have hm₁ := CoalgHom.congr_fun h₁ (a ⊗ₜ[K] rb.left i)
    have hm₃ := CoalgHom.congr_fun h₃ (c ⊗ₜ[K] rb.right i)
    simpa only [CoalgHom.comp_apply, Coalgebra.TensorProduct.map_tmul,
      CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
      Coalgebra.Repr.induced_left, Coalgebra.Repr.induced_right, Function.comp_apply] using
      hm₂.trans (congr_arg m₂' (congr_arg₂ (· ⊗ₜ[K] ·) hm₁ hm₃))
  · change e.toCoalgHom _ =
      sweedlerTernaryRHS _ _ _ ((e.toCoalgHom a ⊗ₜ[K] e.toCoalgHom b) ⊗ₜ[K] e.toCoalgHom c)
    rw [sweedlerTernaryRHS_tmul_repr _ _ _ a b rc,
      sweedlerTernaryRHS_tmul_repr _ _ _ (e.toCoalgHom a) (e.toCoalgHom b)
        (rc.induced e.toCoalgHom), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm₂ := CoalgHom.congr_fun h₂ (m₁ (a ⊗ₜ[K] rc.right i) ⊗ₜ[K] m₃ (b ⊗ₜ[K] rc.left i))
    have hm₁ := CoalgHom.congr_fun h₁ (a ⊗ₜ[K] rc.right i)
    have hm₃ := CoalgHom.congr_fun h₃ (b ⊗ₜ[K] rc.left i)
    simpa only [CoalgHom.comp_apply, Coalgebra.TensorProduct.map_tmul,
      CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
      Coalgebra.Repr.induced_left, Coalgebra.Repr.induced_right, Function.comp_apply] using
      hm₂.trans (congr_arg m₂' (congr_arg₂ (· ⊗ₜ[K] ·) hm₁ hm₃))

theorem isRegularQMagmaCoalgebra_iff [Coalgebra.IsCocomm K C] [Coalgebra.IsCocomm K C']
    {p d : C ⊗[K] C →ₗc[K] C} {p' d' : C' ⊗[K] C' →ₗc[K] C'}
    (e : QCycleIso p d p' d') :
    IsRegularQMagmaCoalgebra p d ↔ IsRegularQMagmaCoalgebra p' d' := by
  rw [Papers.arxiv_2107_08340.isRegularQMagmaCoalgebra_iff_bijective,
    Papers.arxiv_2107_08340.isRegularQMagmaCoalgebra_iff_bijective]
  have he := (TensorProduct.congr e.equiv.toLinearEquiv e.equiv.toLinearEquiv).bijective
  have h1 := he.of_comp_iff' (⇑(galoisMapP p.toLinearMap))
  have h2 := he.of_comp_iff (⇑(galoisMapP p'.toLinearMap))
  have h3 := he.of_comp_iff' (⇑(galoisMapD d.toLinearMap))
  have h4 := he.of_comp_iff (⇑(galoisMapD d'.toLinearMap))
  have hcP := congr_arg DFunLike.coe (conj_galois e.map_p).1
  have hcD := congr_arg DFunLike.coe (conj_galois e.map_d).2
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe] at hcP hcD
  rw [← h1, ← h2, hcP, ← h3, ← h4, hcD]

private lemma satisfiesQCycleEqs_imp {p d : C ⊗[K] C →ₗc[K] C} {p' d' : C' ⊗[K] C' →ₗc[K] C'}
    (f : QCycleIso p d p' d') (h : SatisfiesQCycleEqs p d) : SatisfiesQCycleEqs p' d' := by
  obtain ⟨h₁, h₂, h₃⟩ := (Papers.arxiv_2107_08340.satisfiesQCycleEqs_iff p d).mp h
  have g := f.symm
  have hstep : ∀ {L R : (C' ⊗[K] C') ⊗[K] C' →ₗ[K] C'},
      (∀ a' b' c', g.equiv (L ((a' ⊗ₜ[K] b') ⊗ₜ[K] c')) = g.equiv (R ((a' ⊗ₜ[K] b') ⊗ₜ[K] c'))) →
      L = R := fun hpt ↦ TensorProduct.ext' fun ab c' ↦ by
    induction ab using TensorProduct.inductionOn with
    | tmul a' b' => exact g.equiv.toEquiv.injective (hpt a' b' c')
    | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add]; exact congr_arg₂ (· + ·) hx hy
  refine (Papers.arxiv_2107_08340.satisfiesQCycleEqs_iff p' d').mpr ⟨hstep fun a' b' c' ↦ ?_,
    hstep fun a' b' c' ↦ ?_, hstep fun a' b' c' ↦ ?_⟩
  · rw [(conj_ternary g.map_p g.map_p g.map_d a' b' c').1,
      (conj_ternary g.map_p g.map_p g.map_p a' b' c').2, h₁]
  · rw [(conj_ternary g.map_p g.map_d g.map_p a' b' c').1,
      (conj_ternary g.map_d g.map_p g.map_d a' b' c').2, h₂]
  · rw [(conj_ternary g.map_d g.map_d g.map_d a' b' c').1,
      (conj_ternary g.map_d g.map_d g.map_p a' b' c').2, h₃]

theorem satisfiesQCycleEqs_iff {p d : C ⊗[K] C →ₗc[K] C} {p' d' : C' ⊗[K] C' →ₗc[K] C'}
    (e : QCycleIso p d p' d') : SatisfiesQCycleEqs p d ↔ SatisfiesQCycleEqs p' d' :=
  ⟨satisfiesQCycleEqs_imp e, satisfiesQCycleEqs_imp e.symm⟩

theorem isQCycleCoalgebra_iff [Coalgebra.IsCocomm K C] [Coalgebra.IsCocomm K C']
    {p d : C ⊗[K] C →ₗc[K] C} {p' d' : C' ⊗[K] C' →ₗc[K] C'}
    (e : QCycleIso p d p' d') : IsQCycleCoalgebra p d ↔ IsQCycleCoalgebra p' d' := by
  rw [Papers.arxiv_2107_08340.isQCycleCoalgebra_iff,
    Papers.arxiv_2107_08340.isQCycleCoalgebra_iff, e.isRegularQMagmaCoalgebra_iff,
    e.satisfiesQCycleEqs_iff]

theorem isCycleCoalgebra_iff [Coalgebra.IsCocomm K C] [Coalgebra.IsCocomm K C']
    {p : C ⊗[K] C →ₗc[K] C} {p' : C' ⊗[K] C' →ₗc[K] C'}
    (e : QCycleIso p p p' p') : IsCycleCoalgebra p ↔ IsCycleCoalgebra p' := by
  rw [isCycleCoalgebra_iff_isQCycleCoalgebra, isCycleCoalgebra_iff_isQCycleCoalgebra]
  exact e.isQCycleCoalgebra_iff

end QCycleIso

end QCycleIsomorphisms

/-! ### 2. Equivalence Between Braid Solutions and Regular $q$-Cycle Coalgebras -/

section BraidQCycleEquivalence

universe u v

variable {K : Type u} {C : Type v} [CommRing K] [AddCommGroup C] [Module K C] [Coalgebra K C]
  [Coalgebra.IsCocomm K C]

private noncomputable def proj3_1 : (C ⊗[K] C) ⊗[K] C →ₗc[K] C := fstCoalgHom.comp fstCoalgHom
private noncomputable def proj3_2 : (C ⊗[K] C) ⊗[K] C →ₗc[K] C := sndCoalgHom.comp fstCoalgHom
private noncomputable def proj3_3 : (C ⊗[K] C) ⊗[K] C →ₗc[K] C := sndCoalgHom

private lemma prodCoalgHom_proj3 :
    prodCoalgHom (prodCoalgHom (proj3_1 (K := K) (C := C)) proj3_2) proj3_3 =
      CoalgHom.id K ((C ⊗[K] C) ⊗[K] C) := by
  simp [proj3_1, proj3_2, proj3_3, ← prodCoalgHom_comp]

private lemma prodCoalgHom_map_fst_snd {C₁ C₂ M N : Type*}
    [AddCommGroup C₁] [Module K C₁] [Coalgebra K C₁] [Coalgebra.IsCocomm K C₁]
    [AddCommGroup C₂] [Module K C₂] [Coalgebra K C₂] [Coalgebra.IsCocomm K C₂]
    [AddCommGroup M] [Module K M] [Coalgebra K M] [AddCommGroup N] [Module K N] [Coalgebra K N]
    (f : C₁ →ₗc[K] M) (g : C₂ →ₗc[K] N) :
    prodCoalgHom (f.comp fstCoalgHom) (g.comp sndCoalgHom) = Coalgebra.TensorProduct.map f g := by
  have h1 : fstCoalgHom.comp (Coalgebra.TensorProduct.map f g) = f.comp fstCoalgHom := by
    apply CoalgHom.linearMapOfClass_injective; ext x y; simp
  have h2 : sndCoalgHom.comp (Coalgebra.TensorProduct.map f g) = g.comp sndCoalgHom := by
    apply CoalgHom.linearMapOfClass_injective; ext x y; simp
  rw [← h1, ← h2, prodCoalgHom_comp_fst_snd]

private lemma evalCoalgOp_cancel_of_sweedlerRightAct {D : Type*} [AddCommGroup D] [Module K D]
    [Coalgebra K D] [Coalgebra.IsCocomm K D] {m₁ m₂ : C ⊗[K] C →ₗc[K] C}
    (h : sweedlerRightAct m₁.toLinearMap m₂.toLinearMap =
      (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap)
    (a b : D →ₗc[K] C) :
    evalCoalgOp m₁ (evalCoalgOp m₂ a b) b = a := by
  rw [sweedlerRightAct_coalgHom_eq] at h
  have hc := CoalgHom.ext fun u ↦ LinearMap.congr_fun h u
  simpa only [evalCoalgOp_comp, fstCoalgHom_comp_prodCoalgHom,
    sndCoalgHom_comp_prodCoalgHom] using congr($(hc).comp (prodCoalgHom a b))

omit [Coalgebra.IsCocomm K C] in
private lemma sum_smul_counit {a : C} {ι : Type*} (ra : Coalgebra.Repr K a ι) :
    ∑ i ∈ ra.index, Coalgebra.counit (R := K) (ra.right i) • ra.left i = a := by
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
    congr(TensorProduct.rid K C $(Coalgebra.sum_tmul_counit_eq (R := K) ra))

private lemma sweedlerTernaryLHS_eq_yoneda (m₁ m₂ m₃ : C ⊗[K] C →ₗc[K] C) :
    sweedlerTernaryLHS m₁.toLinearMap m₂.toLinearMap m₃.toLinearMap =
      (evalCoalgOp m₂ (evalCoalgOp m₁ proj3_1 proj3_2)
        (evalCoalgOp m₃ proj3_3 proj3_2)).toLinearMap := by
  have hp12 : prodCoalgHom (proj3_1 (K := K) (C := C)) proj3_2 = fstCoalgHom := by
    simp [proj3_1, proj3_2, ← prodCoalgHom_comp]
  have hp32 : prodCoalgHom (proj3_3 (K := K) (C := C)) proj3_2 =
      (commCoalgEquiv K C C).toCoalgHom.comp
        (Coalgebra.TensorProduct.map sndCoalgHom (CoalgHom.id K C)) := by
    rw [← prodCoalgHom_map_fst_snd (C₁ := C ⊗[K] C) (C₂ := C) sndCoalgHom (CoalgHom.id K C),
      CoalgHom.id_comp, commCoalgEquiv_comp_prodCoalgHom]; rfl
  refine TensorProduct.ext' fun ab c ↦ ?_
  induction ab using TensorProduct.inductionOn with
  | tmul a b =>
    let ra := ℛ K a; let rb := ℛ K b; let rc := ℛ K c
    change sweedlerTernaryLHS m₁.toLinearMap m₂.toLinearMap m₃.toLinearMap ((a ⊗ₜ[K] b) ⊗ₜ[K] c) =
      evalCoalgOp m₂ (evalCoalgOp m₁ proj3_1 proj3_2) (evalCoalgOp m₃ proj3_3 proj3_2)
        ((a ⊗ₜ[K] b) ⊗ₜ[K] c)
    rw [sweedlerTernaryLHS_tmul_repr _ _ _ a c rb, evalCoalgOp_def, evalCoalgOp_def,
      evalCoalgOp_def, CoalgHom.comp_apply, prodCoalgHom_apply, hp12, hp32]
    simp only [TensorProduct.comul_tmul, ← ra.eq, ← rb.eq, ← rc.eq, map_sum,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
      Coalgebra.TensorProduct.map_tmul, CoalgHom.comp_apply, fstCoalgHom_tmul, sndCoalgHom_tmul,
      CoalgHom.id_apply, CoalgEquiv.toCoalgHom_eq_ofClass, CoalgEquiv.coe_coalgHomOfClass,
      commCoalgEquiv_tmul]
    have hterm : ∀ i j k,
        m₂ (m₁ (Coalgebra.counit (R := K) (rc.left k) • (ra.left i ⊗ₜ[K] rb.left j)) ⊗ₜ[K]
            m₃ (rc.right k ⊗ₜ[K] (Coalgebra.counit (R := K) (ra.right i) • rb.right j))) =
          m₂ (m₁ ((Coalgebra.counit (R := K) (ra.right i) • ra.left i) ⊗ₜ[K] rb.left j) ⊗ₜ[K]
            m₃ ((Coalgebra.counit (R := K) (rc.left k) • rc.right k) ⊗ₜ[K] rb.right j)) := by
      intro i j k; congr 1
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, smul_smul, mul_comm]
    simp_rw [hterm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_rhs => arg 2; ext k; rw [← map_sum, ← TensorProduct.sum_tmul, ← map_sum,
      ← TensorProduct.sum_tmul, sum_smul_counit ra]
    rw [← map_sum, ← TensorProduct.tmul_sum, ← map_sum, ← TensorProduct.sum_tmul,
      Coalgebra.sum_counit_smul rc]; rfl
  | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add]; exact congr_arg₂ (· + ·) hx hy

private lemma sweedlerTernaryRHS_eq_yoneda (m₁ m₂ m₃ : C ⊗[K] C →ₗc[K] C) :
    sweedlerTernaryRHS m₁.toLinearMap m₂.toLinearMap m₃.toLinearMap =
      (evalCoalgOp m₂ (evalCoalgOp m₁ proj3_1 proj3_3)
        (evalCoalgOp m₃ proj3_2 proj3_3)).toLinearMap := by
  have hp13 : prodCoalgHom (proj3_1 (K := K) (C := C)) proj3_3 =
      Coalgebra.TensorProduct.map fstCoalgHom (CoalgHom.id K C) := by
    rw [← prodCoalgHom_map_fst_snd (C₁ := C ⊗[K] C) (C₂ := C) fstCoalgHom (CoalgHom.id K C),
      CoalgHom.id_comp]; rfl
  have hp23 : prodCoalgHom (proj3_2 (K := K) (C := C)) proj3_3 =
      Coalgebra.TensorProduct.map sndCoalgHom (CoalgHom.id K C) := by
    rw [← prodCoalgHom_map_fst_snd (C₁ := C ⊗[K] C) (C₂ := C) sndCoalgHom (CoalgHom.id K C),
      CoalgHom.id_comp]; rfl
  refine TensorProduct.ext' fun ab c ↦ ?_
  induction ab using TensorProduct.inductionOn with
  | tmul a b =>
    let ra := ℛ K a; let rb := ℛ K b; let rc := ℛ K c
    have hrc : Coalgebra.comul (R := K) c = ∑ k ∈ rc.index, rc.right k ⊗ₜ[K] rc.left k := by
      rw [← Coalgebra.comm_comul (R := K) c, ← rc.eq, map_sum]; rfl
    change sweedlerTernaryRHS m₁.toLinearMap m₂.toLinearMap m₃.toLinearMap ((a ⊗ₜ[K] b) ⊗ₜ[K] c) =
      evalCoalgOp m₂ (evalCoalgOp m₁ proj3_1 proj3_3) (evalCoalgOp m₃ proj3_2 proj3_3)
        ((a ⊗ₜ[K] b) ⊗ₜ[K] c)
    rw [sweedlerTernaryRHS_tmul_repr _ _ _ a b rc, evalCoalgOp_def, evalCoalgOp_def,
      evalCoalgOp_def, CoalgHom.comp_apply, prodCoalgHom_apply, hp13, hp23]
    simp only [TensorProduct.comul_tmul, ← ra.eq, ← rb.eq, hrc, map_sum,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
      Coalgebra.TensorProduct.map_tmul, CoalgHom.comp_apply, fstCoalgHom_tmul, sndCoalgHom_tmul,
      CoalgHom.id_apply]
    have hterm : ∀ i j k,
        m₂ (m₁ ((Coalgebra.counit (R := K) (rb.left j) • ra.left i) ⊗ₜ[K] rc.right k) ⊗ₜ[K]
            m₃ ((Coalgebra.counit (R := K) (ra.right i) • rb.right j) ⊗ₜ[K] rc.left k)) =
          m₂ (m₁ ((Coalgebra.counit (R := K) (ra.right i) • ra.left i) ⊗ₜ[K] rc.right k) ⊗ₜ[K]
            m₃ ((Coalgebra.counit (R := K) (rb.left j) • rb.right j) ⊗ₜ[K] rc.left k)) := by
      intro i j k; congr 1
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, smul_smul, mul_comm]
    simp_rw [hterm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_rhs => arg 2; ext j; rw [← map_sum, ← TensorProduct.sum_tmul, ← map_sum,
      ← TensorProduct.sum_tmul, sum_smul_counit ra]
    rw [← map_sum, ← TensorProduct.tmul_sum, ← map_sum, ← TensorProduct.sum_tmul,
      Coalgebra.sum_counit_smul rb]; rfl
  | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add]; exact congr_arg₂ (· + ·) hx hy

private lemma satisfiesQCycleEqs_iff_yoneda (p d : C ⊗[K] C →ₗc[K] C) :
    SatisfiesQCycleEqs p d ↔
      ∀ (D : Type v) [AddCommGroup D] [Module K D] [Coalgebra K D] [Coalgebra.IsCocomm K D]
        (x y z : D →ₗc[K] C),
        evalCoalgOp p (evalCoalgOp p x y) (evalCoalgOp d z y) =
          evalCoalgOp p (evalCoalgOp p x z) (evalCoalgOp p y z) ∧
        evalCoalgOp d (evalCoalgOp p x y) (evalCoalgOp p z y) =
          evalCoalgOp p (evalCoalgOp d x z) (evalCoalgOp d y z) ∧
        evalCoalgOp d (evalCoalgOp d x y) (evalCoalgOp d z y) =
          evalCoalgOp d (evalCoalgOp d x z) (evalCoalgOp p y z) := by
  rw [satisfiesQCycleEqs_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩ D _ _ _ _ x y z
    rw [sweedlerTernaryLHS_eq_yoneda, sweedlerTernaryRHS_eq_yoneda] at h₁ h₂ h₃
    replace h₁ := CoalgHom.ext fun u ↦ LinearMap.congr_fun h₁ u
    replace h₂ := CoalgHom.ext fun u ↦ LinearMap.congr_fun h₂ u
    replace h₃ := CoalgHom.ext fun u ↦ LinearMap.congr_fun h₃ u
    let h := prodCoalgHom (prodCoalgHom x y) z
    have hx : proj3_1.comp h = x := by simp [h, proj3_1, CoalgHom.comp_assoc]
    have hy : proj3_2.comp h = y := by simp [h, proj3_2, CoalgHom.comp_assoc]
    have hz : proj3_3.comp h = z := by simp [h, proj3_3]
    exact ⟨by simpa [hx, hy, hz] using congr($(h₁).comp h),
      by simpa [hx, hy, hz] using congr($(h₂).comp h),
      by simpa [hx, hy, hz] using congr($(h₃).comp h)⟩
  · intro hall
    obtain ⟨h₁, h₂, h₃⟩ := hall ((C ⊗[K] C) ⊗[K] C) proj3_1 proj3_2 proj3_3
    refine ⟨?_, ?_, ?_⟩ <;> rw [sweedlerTernaryLHS_eq_yoneda, sweedlerTernaryRHS_eq_yoneda]
    exacts [congr_arg _ h₁, congr_arg _ h₂, congr_arg _ h₃]

private noncomputable def braid12CoalgHom (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) :
    (C ⊗[K] C) ⊗[K] C →ₗc[K] (C ⊗[K] C) ⊗[K] C := CoalgHom.rTensor C s

private noncomputable def braid23CoalgHom (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) :
    (C ⊗[K] C) ⊗[K] C →ₗc[K] (C ⊗[K] C) ⊗[K] C :=
  (Coalgebra.TensorProduct.assoc K K C C C).symm.toCoalgHom.comp
    ((CoalgHom.lTensor C s).comp (Coalgebra.TensorProduct.assoc K K C C C).toCoalgHom)

omit [Coalgebra.IsCocomm K C] in
private lemma braid12CoalgHom_toLinearMap (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) :
    (braid12CoalgHom s).toLinearMap = braidMap12 s.toLinearMap := by
  rw [braidMap12_def]; rfl

omit [Coalgebra.IsCocomm K C] in
private lemma braid23CoalgHom_toLinearMap (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) :
    (braid23CoalgHom s).toLinearMap = braidMap23 s.toLinearMap := by
  rw [braidMap23_def]; rfl

private lemma braid12CoalgHom_comp_prod {D : Type*} [AddCommGroup D] [Module K D] [Coalgebra K D]
    [Coalgebra.IsCocomm K D] (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) (x y z : D →ₗc[K] C) :
    (braid12CoalgHom s).comp (prodCoalgHom (prodCoalgHom x y) z) =
      prodCoalgHom (prodCoalgHom (evalCoalgOp (braidLeftComp s) x y)
        (evalCoalgOp (braidRightComp s) x y)) z := by
  rw [braid12CoalgHom, CoalgHom.rTensor, tensorMap_comp_prodCoalgHom, CoalgHom.id_comp]
  conv_lhs => rw [← prodCoalgHom_braidLeftComp_braidRightComp s]
  rw [prodCoalgHom_comp, ← evalCoalgOp_def, ← evalCoalgOp_def]

private lemma braid23CoalgHom_comp_prod {D : Type*} [AddCommGroup D] [Module K D] [Coalgebra K D]
    [Coalgebra.IsCocomm K D] (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) (x y z : D →ₗc[K] C) :
    (braid23CoalgHom s).comp (prodCoalgHom (prodCoalgHom x y) z) =
      prodCoalgHom (prodCoalgHom x (evalCoalgOp (braidLeftComp s) y z))
        (evalCoalgOp (braidRightComp s) y z) := by
  rw [braid23CoalgHom, CoalgHom.comp_assoc, CoalgHom.comp_assoc, assoc_comp_prodCoalgHom,
    CoalgHom.lTensor, tensorMap_comp_prodCoalgHom, CoalgHom.id_comp]
  conv_lhs => rw [← prodCoalgHom_braidLeftComp_braidRightComp s]
  rw [prodCoalgHom_comp, assoc_symm_comp_prodCoalgHom, ← evalCoalgOp_def, ← evalCoalgOp_def]

private lemma isSetTheoreticBraidSolution_iff_yoneda (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) :
    IsSetTheoreticBraidSolution s ↔
      ∀ (D : Type v) [AddCommGroup D] [Module K D] [Coalgebra K D] [Coalgebra.IsCocomm K D]
        (x y z : D →ₗc[K] C),
        let L := evalCoalgOp (braidLeftComp s)
        let R := evalCoalgOp (braidRightComp s)
        L (L x y) (L (R x y) z) = L x (L y z) ∧
          R (L x y) (L (R x y) z) = L (R x (L y z)) (R y z) ∧
          R (R x y) z = R (R x (L y z)) (R y z) := by
  have heq : IsSetTheoreticBraidSolution s ↔
      (braid12CoalgHom s).comp ((braid23CoalgHom s).comp (braid12CoalgHom s)) =
        (braid23CoalgHom s).comp ((braid12CoalgHom s).comp (braid23CoalgHom s)) := by
    rw [isSetTheoreticBraidSolution_iff, isBraidSolution_iff,
      ← CoalgHom.linearMapOfClass_injective.eq_iff]
    simp only [CoalgHom.comp_toLinearMap]
    simp only [← CoalgHom.toLinearMap_eq_ofClass, braid12CoalgHom_toLinearMap,
      braid23CoalgHom_toLinearMap]
  rw [heq]; constructor
  · intro h D _ _ _ _ x y z
    have hcomp : ((braid12CoalgHom s).comp ((braid23CoalgHom s).comp (braid12CoalgHom s))).comp
        (prodCoalgHom (prodCoalgHom x y) z) =
        ((braid23CoalgHom s).comp ((braid12CoalgHom s).comp (braid23CoalgHom s))).comp
          (prodCoalgHom (prodCoalgHom x y) z) := by rw [h]
    simp only [CoalgHom.comp_assoc, braid12CoalgHom_comp_prod, braid23CoalgHom_comp_prod] at hcomp
    have h3 := congr(sndCoalgHom.comp $hcomp); have h12 := congr(fstCoalgHom.comp $hcomp)
    simp only [fstCoalgHom_comp_prodCoalgHom, sndCoalgHom_comp_prodCoalgHom] at h3 h12
    exact ⟨by simpa using congr(fstCoalgHom.comp $h12),
      by simpa using congr(sndCoalgHom.comp $h12), h3⟩
  · intro hall
    obtain ⟨h1, h2, h3⟩ := hall ((C ⊗[K] C) ⊗[K] C) proj3_1 proj3_2 proj3_3
    have hL : (braid12CoalgHom s).comp ((braid23CoalgHom s).comp (braid12CoalgHom s)) =
        ((braid12CoalgHom s).comp ((braid23CoalgHom s).comp (braid12CoalgHom s))).comp
          (prodCoalgHom (prodCoalgHom proj3_1 proj3_2) proj3_3) := by
      rw [prodCoalgHom_proj3, CoalgHom.comp_id]
    have hR : (braid23CoalgHom s).comp ((braid12CoalgHom s).comp (braid23CoalgHom s)) =
        ((braid23CoalgHom s).comp ((braid12CoalgHom s).comp (braid23CoalgHom s))).comp
          (prodCoalgHom (prodCoalgHom proj3_1 proj3_2) proj3_3) := by
      rw [prodCoalgHom_proj3, CoalgHom.comp_id]
    rw [hL, hR]
    simp only [CoalgHom.comp_assoc, braid12CoalgHom_comp_prod, braid23CoalgHom_comp_prod,
      h1, h2, h3]

private lemma set_braid_iff_qcycle {X : Type*} (mul div exp : X → X → X)
    (hExpL : ∀ a b, mul (exp a b) b = a) (hExpR : ∀ a b, exp (mul a b) b = a) :
    (∀ x y z : X,
      let L := fun a b ↦ div b (exp a b)
      let R := exp
      L (L x y) (L (R x y) z) = L x (L y z) ∧
        R (L x y) (L (R x y) z) = L (R x (L y z)) (R y z) ∧
        R (R x y) z = R (R x (L y z)) (R y z)) ↔
    (∀ a b c : X,
      mul (mul a b) (div c b) = mul (mul a c) (mul b c) ∧
        div (mul a b) (mul c b) = mul (div a c) (div b c) ∧
        div (div a b) (div c b) = div (div a c) (mul b c)) := by
  dsimp only
  have hB3 : (∀ x y z, exp (exp x y) z = exp (exp x (div z (exp y z))) (exp y z)) ↔
      (∀ v w z, mul (mul v w) (div z w) = mul (mul v z) (mul w z)) := by
    constructor
    · intro h v w z
      have h' := h (mul (mul v z) (mul w z)) (mul w z) z
      rw [hExpR, hExpR, hExpR] at h'
      have h'' := congr_arg (fun t ↦ mul (mul t w) (div z w)) h'; rwa [hExpL, hExpL] at h''
    · intro h x y z
      have h' := h (exp (exp x y) z) (exp y z) z; rw [hExpL, hExpL] at h'
      have h'' := congr_arg (fun t ↦ exp (exp t (div z (exp y z))) (exp y z)) h'
      rwa [hExpR, hExpR, hExpL] at h''
  constructor
  · intro hB
    have h1 := hB3.mp fun x y z ↦ (hB x y z).2.2
    have h2 : ∀ w v z, div (mul w z) (mul v z) = mul (div w v) (div z v) := by
      intro w v z
      have h' := (hB (mul (mul v z) (mul w z)) (mul w z) z).2.1
      rw [hExpR, hExpR, hExpR, ← h1, hExpR, hExpR] at h'
      have h'' := congr_arg (fun t ↦ mul t (div z v)) h'; rwa [hExpL] at h''
    refine fun a b c ↦ ⟨h1 a b c, h2 a c b, ?_⟩
    have h' := (hB (mul (mul b a) (mul c a)) (mul c a) a).1
    rwa [hExpR, hExpR, hExpR, h2, hExpR, ← h1, hExpR] at h'
  · intro hQ x y z
    have h3 := hB3.mpr fun v w z ↦ (hQ v w z).1
    have h2 : exp (div y (exp x y)) (div z (exp (exp x y) z)) =
        div (exp y z) (exp (exp x (div z (exp y z))) (exp y z)) := by
      have h' := (hQ (exp y z) z (exp (exp x y) z)).2.1; rw [hExpL, hExpL] at h'
      have h'' := congr_arg (fun t ↦ exp t (div z (exp (exp x y) z))) h'
      rw [hExpR] at h''; rw [← h3 x y z]; exact h''
    refine ⟨?_, h2, h3 x y z⟩
    have h' := (hQ z (exp (exp x y) z) (exp y z)).2.2
    conv_rhs at h' => rw [h3 x y z, hExpL]
    rw [h2, ← h3 x y z]; exact h'

/-- Theorem 1.5 (forward): a bijective left non-degenerate set-theoretic braid solution $s$
induces a regular $q$-cycle coalgebra $(C, \mathfrak{p}, \mathfrak{d})$. -/
theorem isQCycleCoalgebra_of_braidSolution {s : C ⊗[K] C →ₗc[K] C ⊗[K] C}
    (hbij : Function.Bijective s) (hs : IsLeftNondegenerate s)
    (hbraid : IsSetTheoreticBraidSolution s) :
    IsQCycleCoalgebra (leftNondegenP hs) (leftNondegenD hs) := by
  have hreg : IsRegularQMagmaCoalgebra (leftNondegenP hs) (leftNondegenD hs) := by
    rw [isRegularQMagmaCoalgebra_iff_bijective]
    have hp := (isLeftNondegenerateFor_iff_galoisMapP s (leftNondegenP hs).toLinearMap).mp
      (isLeftNondegenerateFor_leftNondegenP hs)
    refine ⟨⟨Function.LeftInverse.injective (g := galoisMapP (braidRightComp s).toLinearMap)
          (LinearMap.congr_fun hp.2),
        Function.RightInverse.surjective (g := galoisMapP (braidRightComp s).toLinearMap)
          (LinearMap.congr_fun hp.1)⟩, ?_⟩
    have hfac : (s : C ⊗[K] C → C ⊗[K] C) = ⇑(galoisMapD (leftNondegenD hs).toLinearMap) ∘
        (⇑(commCoalgEquiv K C C).toLinearEquiv ∘ ⇑(galoisMapP (braidRightComp s).toLinearMap)) := by
      ext x
      simpa [galoisMapDCoalgHom_apply, galoisMapPCoalgHom_apply] using
        CoalgHom.congr_fun hs.eq_galoisMapD_comp x
    have hs2 := (isLeftNondegenerate_iff_bijective_galoisMapP s).mp hs
    exact (Function.Bijective.of_comp_iff ⇑(galoisMapD (leftNondegenD hs).toLinearMap)
      ((commCoalgEquiv K C C).bijective.comp hs2)).mp (by rwa [← hfac])
  refine (isQCycleCoalgebra_iff _ _).mpr
    ⟨hreg, (satisfiesQCycleEqs_iff_yoneda _ _).mpr fun D _ _ _ _ x y z ↦ ?_⟩
  have ⟨hpL, hpR⟩ := (isLeftNondegenerateFor_iff _ _).mp (isLeftNondegenerateFor_leftNondegenP hs)
  have hExpL : ∀ a b : D →ₗc[K] C,
      evalCoalgOp (leftNondegenP hs) (evalCoalgOp (braidRightComp s) a b) b = a :=
    evalCoalgOp_cancel_of_sweedlerRightAct hpL
  have hExpR : ∀ a b : D →ₗc[K] C,
      evalCoalgOp (braidRightComp s) (evalCoalgOp (leftNondegenP hs) a b) b = a :=
    evalCoalgOp_cancel_of_sweedlerRightAct hpR
  have hL : ∀ a b : D →ₗc[K] C,
      evalCoalgOp (leftNondegenD hs) b (evalCoalgOp (braidRightComp s) a b) =
        evalCoalgOp (braidLeftComp s) a b := fun a b ↦ by
    rw [evalCoalgOp_leftNondegenD, hExpL]
  exact (set_braid_iff_qcycle (evalCoalgOp (leftNondegenP hs)) (evalCoalgOp (leftNondegenD hs))
    (evalCoalgOp (braidRightComp s)) hExpL hExpR).mp
    (fun a b c ↦ by
      have hc := (isSetTheoreticBraidSolution_iff_yoneda s).mp hbraid D a b c
      simpa only [hL] using hc) x y z

/-- Left component ${}^a b \coloneqq b_{(2)} \mathbin{:} a^{b_{(1)}}$ from a regular $q$-magma
coalgebra $(C, p, d)$. -/
noncomputable def qCycleLeftAct (p d : C ⊗[K] C →ₗc[K] C)
    (hreg : IsRegularQMagmaCoalgebra p d) : C ⊗[K] C →ₗc[K] C :=
  d.comp ((commCoalgEquiv K C C).toCoalgHom.comp (galoisMapPCoalgHom (regExpMap hreg)))

theorem qCycleLeftAct_def (p d : C ⊗[K] C →ₗc[K] C) (hreg : IsRegularQMagmaCoalgebra p d) :
    qCycleLeftAct p d hreg =
      d.comp ((commCoalgEquiv K C C).toCoalgHom.comp (galoisMapPCoalgHom (regExpMap hreg))) := by
  rfl

/-- Theorem 1.5 (reverse construction): $s(a \otimes b) \coloneqq {}^{a_{(1)}} b_{(2)} \otimes
a_{(2)}^{b_{(1)}}$ for a regular $q$-magma coalgebra $(C, p, d)$. -/
noncomputable def qCycleBraidSol (p d : C ⊗[K] C →ₗc[K] C)
    (hreg : IsRegularQMagmaCoalgebra p d) : C ⊗[K] C →ₗc[K] C ⊗[K] C :=
  prodCoalgHom (qCycleLeftAct p d hreg) (regExpMap hreg)

theorem qCycleBraidSol_def (p d : C ⊗[K] C →ₗc[K] C) (hreg : IsRegularQMagmaCoalgebra p d) :
    qCycleBraidSol p d hreg = prodCoalgHom (qCycleLeftAct p d hreg) (regExpMap hreg) := by rfl

@[simp] theorem braidLeftComp_qCycleBraidSol (p d : C ⊗[K] C →ₗc[K] C)
    (hreg : IsRegularQMagmaCoalgebra p d) :
    braidLeftComp (qCycleBraidSol p d hreg) = qCycleLeftAct p d hreg := by
  rw [braidLeftComp_def, qCycleBraidSol_def, fstCoalgHom_comp_prodCoalgHom]

@[simp] theorem braidRightComp_qCycleBraidSol (p d : C ⊗[K] C →ₗc[K] C)
    (hreg : IsRegularQMagmaCoalgebra p d) :
    braidRightComp (qCycleBraidSol p d hreg) = regExpMap hreg := by
  rw [braidRightComp_def, qCycleBraidSol_def, sndCoalgHom_comp_prodCoalgHom]

private lemma qCycleBraidSol_eq_galoisComp (p d : C ⊗[K] C →ₗc[K] C)
    (hreg : IsRegularQMagmaCoalgebra p d) :
    qCycleBraidSol p d hreg = (galoisMapDCoalgHom d).comp
      ((commCoalgEquiv K C C).toCoalgHom.comp (galoisMapPCoalgHom (regExpMap hreg))) := by
  rw [galoisMapDCoalgHom_eq_galoisMapPCoalgHom, galoisMapPCoalgHom_eq_prodCoalgHom,
    galoisMapPCoalgHom_eq_prodCoalgHom (regExpMap hreg), commCoalgEquiv_comp_prodCoalgHom,
    prodCoalgHom_comp, sndCoalgHom_comp_prodCoalgHom, qCycleBraidSol_def, qCycleLeftAct_def,
    galoisMapPCoalgHom_eq_prodCoalgHom, commCoalgEquiv_comp_prodCoalgHom]

theorem bijective_qCycleBraidSol (p d : C ⊗[K] C →ₗc[K] C)
    (hreg : IsRegularQMagmaCoalgebra p d) :
    Function.Bijective (qCycleBraidSol p d hreg) := by
  have ⟨_, hbijD⟩ := (isRegularQMagmaCoalgebra_iff_bijective p d).mp hreg
  have hbijE : Function.Bijective (galoisMapP (regExpMap hreg).toLinearMap) := by
    have ⟨hpL, hpR⟩ :=
      ((isRegularQMagmaFor_iff _ _ _ _).mp (isRegularQMagmaFor_regExpMap_regSubMap hreg)).1
    rw [sweedlerRightAct_eq_fst_iff] at hpL hpR
    exact ⟨Function.LeftInverse.injective (g := galoisMapP p.toLinearMap) (LinearMap.congr_fun hpL),
      Function.RightInverse.surjective (g := galoisMapP p.toLinearMap) (LinearMap.congr_fun hpR)⟩
  have hfac : (qCycleBraidSol p d hreg : C ⊗[K] C → C ⊗[K] C) =
      ⇑(galoisMapD d.toLinearMap) ∘
        (⇑(commCoalgEquiv K C C).toLinearEquiv ∘ ⇑(galoisMapP (regExpMap hreg).toLinearMap)) := by
    ext x
    simpa [galoisMapDCoalgHom_apply, galoisMapPCoalgHom_apply] using
      CoalgHom.congr_fun (qCycleBraidSol_eq_galoisComp p d hreg) x
  rw [hfac]
  exact hbijD.comp ((commCoalgEquiv K C C).bijective.comp hbijE)

theorem isLeftNondegenerate_qCycleBraidSol (p d : C ⊗[K] C →ₗc[K] C)
    (hreg : IsRegularQMagmaCoalgebra p d) :
    IsLeftNondegenerate (qCycleBraidSol p d hreg) :=
  (isLeftNondegenerate_iff _).mpr ⟨p.toLinearMap, by
    rw [isLeftNondegenerateFor_iff, braidRightComp_qCycleBraidSol]
    exact ((isRegularQMagmaFor_iff _ _ _ _).mp (isRegularQMagmaFor_regExpMap_regSubMap hreg)).1⟩

@[simp] theorem leftNondegenP_qCycleBraidSol (p d : C ⊗[K] C →ₗc[K] C)
    (hreg : IsRegularQMagmaCoalgebra p d) :
    leftNondegenP (isLeftNondegenerate_qCycleBraidSol p d hreg) = p := by
  apply CoalgHom.linearMapOfClass_injective
  refine (isLeftNondegenerateFor_leftNondegenP
    (isLeftNondegenerate_qCycleBraidSol p d hreg)).unique ?_
  rw [isLeftNondegenerateFor_iff, braidRightComp_qCycleBraidSol]
  exact ((isRegularQMagmaFor_iff _ _ _ _).mp (isRegularQMagmaFor_regExpMap_regSubMap hreg)).1

@[simp] theorem leftNondegenD_qCycleBraidSol (p d : C ⊗[K] C →ₗc[K] C)
    (hreg : IsRegularQMagmaCoalgebra p d) :
    leftNondegenD (isLeftNondegenerate_qCycleBraidSol p d hreg) = d := by
  rw [leftNondegenD_def, leftNondegenP_qCycleBraidSol, braidLeftComp_qCycleBraidSol,
    qCycleLeftAct_def, CoalgHom.comp_assoc, CoalgHom.comp_assoc,
    ← CoalgHom.comp_assoc (galoisMapPCoalgHom (regExpMap hreg))]
  have hcancel : (galoisMapPCoalgHom (regExpMap hreg)).comp (galoisMapPCoalgHom p) =
      CoalgHom.id K (C ⊗[K] C) := by
    have ⟨_, hpR⟩ :=
      ((isRegularQMagmaFor_iff _ _ _ _).mp (isRegularQMagmaFor_regExpMap_regSubMap hreg)).1
    rw [sweedlerRightAct_eq_fst_iff] at hpR
    apply CoalgHom.linearMapOfClass_injective; simpa using hpR
  rw [hcancel, CoalgHom.id_comp]; apply CoalgHom.linearMapOfClass_injective; ext a b; simp

private lemma evalCoalgOp_qCycleLeftAct {D : Type*} [AddCommGroup D] [Module K D] [Coalgebra K D]
    [Coalgebra.IsCocomm K D] (p d : C ⊗[K] C →ₗc[K] C) (hreg : IsRegularQMagmaCoalgebra p d)
    (a b : D →ₗc[K] C) :
    evalCoalgOp (qCycleLeftAct p d hreg) a b =
      evalCoalgOp d b (evalCoalgOp (regExpMap hreg) a b) := by
  rw [evalCoalgOp_def, qCycleLeftAct_def, CoalgHom.comp_assoc, CoalgHom.comp_assoc,
    galoisMapPCoalgHom_eq_prodCoalgHom, prodCoalgHom_comp, sndCoalgHom_comp_prodCoalgHom,
    commCoalgEquiv_comp_prodCoalgHom, ← evalCoalgOp_def, ← evalCoalgOp_def]

private lemma qCycle_yoneda_step (p d : C ⊗[K] C →ₗc[K] C) (hreg : IsRegularQMagmaCoalgebra p d)
    (D : Type v) [AddCommGroup D] [Module K D] [Coalgebra K D] [Coalgebra.IsCocomm K D] :
    (∀ x y z : D →ₗc[K] C,
      let L := evalCoalgOp (braidLeftComp (qCycleBraidSol p d hreg))
      let R := evalCoalgOp (braidRightComp (qCycleBraidSol p d hreg))
      L (L x y) (L (R x y) z) = L x (L y z) ∧
        R (L x y) (L (R x y) z) = L (R x (L y z)) (R y z) ∧
        R (R x y) z = R (R x (L y z)) (R y z)) ↔
    (∀ x y z : D →ₗc[K] C,
      evalCoalgOp p (evalCoalgOp p x y) (evalCoalgOp d z y) =
        evalCoalgOp p (evalCoalgOp p x z) (evalCoalgOp p y z) ∧
      evalCoalgOp d (evalCoalgOp p x y) (evalCoalgOp p z y) =
        evalCoalgOp p (evalCoalgOp d x z) (evalCoalgOp d y z) ∧
      evalCoalgOp d (evalCoalgOp d x y) (evalCoalgOp d z y) =
        evalCoalgOp d (evalCoalgOp d x z) (evalCoalgOp p y z)) := by
  have ⟨hpL, hpR⟩ :=
    ((isRegularQMagmaFor_iff _ _ _ _).mp (isRegularQMagmaFor_regExpMap_regSubMap hreg)).1
  have hExpL : ∀ a b : D →ₗc[K] C, evalCoalgOp p (evalCoalgOp (regExpMap hreg) a b) b = a :=
    evalCoalgOp_cancel_of_sweedlerRightAct hpL
  have hExpR : ∀ a b : D →ₗc[K] C, evalCoalgOp (regExpMap hreg) (evalCoalgOp p a b) b = a :=
    evalCoalgOp_cancel_of_sweedlerRightAct hpR
  simp only [braidLeftComp_qCycleBraidSol, braidRightComp_qCycleBraidSol,
    evalCoalgOp_qCycleLeftAct]
  exact set_braid_iff_qcycle (evalCoalgOp p) (evalCoalgOp d) (evalCoalgOp (regExpMap hreg))
    hExpL hExpR

/-- Theorem 1.5 (reverse): `qCycleBraidSol p d hreg` satisfies the braid equation iff $(C, p, d)$
satisfies the three $q$-cycle equations. -/
theorem isSetTheoreticBraidSolution_qCycleBraidSol_iff (p d : C ⊗[K] C →ₗc[K] C)
    (hreg : IsRegularQMagmaCoalgebra p d) :
    IsSetTheoreticBraidSolution (qCycleBraidSol p d hreg) ↔ SatisfiesQCycleEqs p d := by
  rw [isSetTheoreticBraidSolution_iff_yoneda, satisfiesQCycleEqs_iff_yoneda]
  simp only [qCycle_yoneda_step p d hreg]

theorem IsQCycleCoalgebra.qCycleBraidSol_spec {p d : C ⊗[K] C →ₗc[K] C}
    (h : IsQCycleCoalgebra p d) :
    Function.Bijective (qCycleBraidSol p d ((isQCycleCoalgebra_iff p d).mp h).1) ∧
      IsLeftNondegenerate (qCycleBraidSol p d ((isQCycleCoalgebra_iff p d).mp h).1) ∧
      IsSetTheoreticBraidSolution (qCycleBraidSol p d ((isQCycleCoalgebra_iff p d).mp h).1) := by
  obtain ⟨hreg, hcyc⟩ := (isQCycleCoalgebra_iff p d).mp h
  exact ⟨bijective_qCycleBraidSol p d hreg, isLeftNondegenerate_qCycleBraidSol p d hreg,
    (isSetTheoreticBraidSolution_qCycleBraidSol_iff p d hreg).mpr hcyc⟩

/-- Remark 1.7: `qCycleBraidSol p d hreg` is involutive iff $p = d$. -/
theorem involutive_qCycleBraidSol_iff (p d : C ⊗[K] C →ₗc[K] C)
    (hreg : IsRegularQMagmaCoalgebra p d) :
    Function.Involutive (qCycleBraidSol p d hreg) ↔ p = d := by
  let s := qCycleBraidSol p d hreg
  let q := qCycleLeftAct p d hreg
  let e := regExpMap hreg
  let f1 : C ⊗[K] C →ₗc[K] C := fstCoalgHom
  let f2 : C ⊗[K] C →ₗc[K] C := sndCoalgHom
  have hinv_eq : Function.Involutive s ↔
      f1.comp (s.comp s) = f1 ∧ f2.comp (s.comp s) = f2 := by
    have hcomp : Function.Involutive s ↔ s.comp s = CoalgHom.id K (C ⊗[K] C) :=
      ⟨fun h ↦ CoalgHom.ext h, fun h x ↦ CoalgHom.congr_fun h x⟩
    rw [hcomp, ← (coalgHomTensorEquiv K (C ⊗[K] C) C C).injective.eq_iff, Prod.ext_iff]
    simp [f1, f2]
  refine hinv_eq.trans ?_
  have ⟨hpL, hpR⟩ :=
    ((isRegularQMagmaFor_iff _ _ _ _).mp (isRegularQMagmaFor_regExpMap_regSubMap hreg)).1
  have hExpL : ∀ a b : (C ⊗[K] C) →ₗc[K] C, evalCoalgOp p (evalCoalgOp e a b) b = a :=
    evalCoalgOp_cancel_of_sweedlerRightAct hpL
  have hExpR : ∀ a b : (C ⊗[K] C) →ₗc[K] C, evalCoalgOp e (evalCoalgOp p a b) b = a :=
    evalCoalgOp_cancel_of_sweedlerRightAct hpR
  have hs1 : f1.comp (s.comp s) = evalCoalgOp d e (evalCoalgOp e q e) := by
    rw [← CoalgHom.comp_assoc, ← braidLeftComp_def]
    dsimp only [s]
    rw [braidLeftComp_qCycleBraidSol, qCycleBraidSol_def, ← evalCoalgOp_def]
    exact evalCoalgOp_qCycleLeftAct p d hreg q e
  have hs2 : f2.comp (s.comp s) = evalCoalgOp e q e := by
    rw [← CoalgHom.comp_assoc, ← braidRightComp_def]
    dsimp only [s]
    rw [braidRightComp_qCycleBraidSol, qCycleBraidSol_def, ← evalCoalgOp_def]
  rw [hs1, hs2]
  have hp_id : evalCoalgOp e (evalCoalgOp p f2 e) e = f2 := hExpR f2 e
  constructor
  · rintro ⟨_, h2⟩
    have hq : q = evalCoalgOp p f2 e := by
      rw [← hExpL q e, ← hExpL (evalCoalgOp p f2 e) e, h2, hp_id]
    let u : C ⊗[K] C →ₗc[K] C := evalCoalgOp p f2 f1
    have hu : evalCoalgOp e u f1 = f2 := hExpR f2 f1
    calc p = evalCoalgOp p f1 f2 := (evalCoalgOp_fst_snd p).symm
      _ = evalCoalgOp p f1 (evalCoalgOp e u f1) := by rw [hu]
      _ = (evalCoalgOp p f2 e).comp (prodCoalgHom u f1) := by
        rw [evalCoalgOp_comp, sndCoalgHom_comp_prodCoalgHom, ← evalCoalgOp_def]
      _ = q.comp (prodCoalgHom u f1) := by rw [← hq]
      _ = evalCoalgOp q u f1 := (evalCoalgOp_def q u f1).symm
      _ = evalCoalgOp d f1 (evalCoalgOp e u f1) := evalCoalgOp_qCycleLeftAct p d hreg u f1
      _ = evalCoalgOp d f1 f2 := by rw [hu]
      _ = d := evalCoalgOp_fst_snd d
  · intro hpd
    have hself : q = evalCoalgOp p f2 e := by
      calc q = evalCoalgOp d f2 e := by
            dsimp only [q]
            rw [qCycleLeftAct_def, galoisMapPCoalgHom_eq_prodCoalgHom,
              commCoalgEquiv_comp_prodCoalgHom, ← evalCoalgOp_def]
        _ = evalCoalgOp p f2 e := congrArg (fun m ↦ evalCoalgOp m f2 e) hpd.symm
    rw [hself, hp_id]
    refine ⟨?_, rfl⟩
    rw [congrArg (fun m ↦ evalCoalgOp m e f2) hpd.symm, ← evalCoalgOp_fst_snd e]
    exact hExpL f1 f2

/-- Remark 1.7: a $q$-cycle coalgebra is a cycle coalgebra iff its braid solution is involutive. -/
theorem isCycleCoalgebra_iff_involutive {p d : C ⊗[K] C →ₗc[K] C}
    (h : IsQCycleCoalgebra p d) :
    p = d ↔ Function.Involutive (qCycleBraidSol p d ((isQCycleCoalgebra_iff p d).mp h).1) :=
  (involutive_qCycleBraidSol_iff p d ((isQCycleCoalgebra_iff p d).mp h).1).symm

/-- Non-vacuity check: `fstCoalgHom` defines a cycle coalgebra on any cocommutative coalgebra. -/
theorem isCycleCoalgebra_fstCoalgHom :
    IsCycleCoalgebra (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)) := by
  have hreg : IsRegularQMagmaCoalgebra (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)) fstCoalgHom := by
    rw [isRegularQMagmaCoalgebra_iff_bijective, galoisMapD_eq_galoisMapP, galoisMapP_fstCoalgHom]
    exact ⟨Function.bijective_id, Function.bijective_id⟩
  refine (isCycleCoalgebra_iff _).mpr
    ⟨(isRegularMagmaCoalgebra_iff _).mpr hreg, (satisfiesQCycleEqs_self_iff _).mp
      ((satisfiesQCycleEqs_iff_yoneda _ _).mpr fun D _ _ _ _ x y z ↦ by simp)⟩

end BraidQCycleEquivalence

end Papers.arxiv_2107_08340
