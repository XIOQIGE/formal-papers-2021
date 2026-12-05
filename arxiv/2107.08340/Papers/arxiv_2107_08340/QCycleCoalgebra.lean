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

public import Mathlib.RingTheory.Coalgebra.TensorProduct

/-!
# Regular $q$-Cycle Coalgebras and Left Non-Degenerate Coalgebra Maps

Formalizes cocommutative $q$-magma, $q$-cycle, and cycle coalgebras, the Cartesian product
structure of cocommutative coalgebras, Galois maps, left non-degenerate coalgebra endomorphisms,
and the braid equation over a commutative ring $K$ (`arXiv:2107.08340v1`, Section 1).

## Main declarations

* `Papers.arxiv_2107_08340.fstCoalgHom`, `Papers.arxiv_2107_08340.sndCoalgHom`,
  `Papers.arxiv_2107_08340.prodCoalgHom`, `Papers.arxiv_2107_08340.coalgHomTensorEquiv`,
  `Papers.arxiv_2107_08340.braidLeftComp`, `Papers.arxiv_2107_08340.braidRightComp`:
  projections, universal pairing, and unique decomposition of coalgebra endomorphisms.
* `Papers.arxiv_2107_08340.galoisMapP`, `Papers.arxiv_2107_08340.galoisMapD`,
  `Papers.arxiv_2107_08340.sweedlerRightAct`, `Papers.arxiv_2107_08340.sweedlerRightDivAct`,
  `Papers.arxiv_2107_08340.evalCoalgOp`: Galois maps and Sweedler right actions.
* `Papers.arxiv_2107_08340.IsLeftNondegenerateFor`,
  `Papers.arxiv_2107_08340.IsLeftNondegenerate`, `Papers.arxiv_2107_08340.leftNondegenP`,
  `Papers.arxiv_2107_08340.leftNondegenD`: left non-degeneracy and coalgebra lifts (Def. 1.1).
* `Papers.arxiv_2107_08340.braidMap12`, `Papers.arxiv_2107_08340.braidMap23`,
  `Papers.arxiv_2107_08340.IsBraidSolution`,
  `Papers.arxiv_2107_08340.IsSetTheoreticBraidSolution`: braid equation (Def. 1.2).
* `Papers.arxiv_2107_08340.IsRegularQMagmaCoalgebra`,
  `Papers.arxiv_2107_08340.SatisfiesQCycleEqs`, `Papers.arxiv_2107_08340.IsQCycleCoalgebra`,
  `Papers.arxiv_2107_08340.IsRegularMagmaCoalgebra`, `Papers.arxiv_2107_08340.SatisfiesCycleEq`,
  `Papers.arxiv_2107_08340.IsCycleCoalgebra`: regular $q$-magma, $q$-cycle, and cycle
  coalgebras (Defs. 1.3, 1.6; Rem. 1.4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_08340

open scoped TensorProduct Coalgebra

/-! ### 1. Cartesian Product Structure of Cocommutative Coalgebras -/

section ProductStructure

variable {K D E C C₁ C₂ C₃ : Type*} [CommRing K]
  [AddCommGroup D] [Module K D] [Coalgebra K D] [AddCommGroup E] [Module K E] [Coalgebra K E]
  [AddCommGroup C] [Module K C] [Coalgebra K C] [AddCommGroup C₁] [Module K C₁] [Coalgebra K C₁]
  [AddCommGroup C₂] [Module K C₂] [Coalgebra K C₂] [AddCommGroup C₃] [Module K C₃] [Coalgebra K C₃]

private lemma sum_smul_counit {A : Type*} [AddCommGroup A] [Module K A] [Coalgebra K A]
    {a : A} {ι : Type*} (ra : Coalgebra.Repr K a ι) :
    ∑ i ∈ ra.index, Coalgebra.counit (R := K) (ra.right i) • ra.left i = a := by
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
    congr(TensorProduct.rid K A $(Coalgebra.sum_tmul_counit_eq (R := K) ra))

variable (K C₁ C₂) in
/-- Tensor-factor swap $C_1 \otimes_K C_2 \simeq C_2 \otimes_K C_1$ as a coalgebra equivalence. -/
noncomputable def commCoalgEquiv : C₁ ⊗[K] C₂ ≃ₗc[K] C₂ ⊗[K] C₁ :=
  { TensorProduct.comm K C₁ C₂ with
    counit_comp := by ext x y; simp [smul_eq_mul, mul_comm]
    map_comp_comul := by
      refine TensorProduct.ext' fun x y ↦ ?_; let rx := ℛ K x; let ry := ℛ K y
      dsimp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        TensorProduct.comm_tmul, TensorProduct.comul_tmul]
      rw [← rx.eq, ← ry.eq]
      simp only [map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
        TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul]
      exact Finset.sum_comm }

@[simp, grind =] theorem commCoalgEquiv_tmul (x : C₁) (y : C₂) :
    commCoalgEquiv K C₁ C₂ (x ⊗ₜ[K] y) = y ⊗ₜ[K] x := by rfl

@[simp] theorem commCoalgEquiv_symm : (commCoalgEquiv K C₁ C₂).symm = commCoalgEquiv K C₂ C₁ := by
  ext x; induction x using TensorProduct.inductionOn with
  | tmul _ _ => rfl | add _ _ hx hy => simp [map_add, hx, hy]

/-- Left projection $(\mathrm{id}_{C_1} \otimes \epsilon_{C_2}) : C_1 \otimes_K C_2 \to C_1$. -/
noncomputable def fstCoalgHom : C₁ ⊗[K] C₂ →ₗc[K] C₁ :=
  (Coalgebra.TensorProduct.rid K K C₁).toCoalgHom.comp
    (CoalgHom.lTensor C₁ (Coalgebra.counitCoalgHom K C₂))

@[simp, grind =] theorem fstCoalgHom_tmul (a : C₁) (b : C₂) :
    fstCoalgHom (a ⊗ₜ[K] b) = Coalgebra.counit (R := K) b • a := by rfl

/-- Right projection $(\epsilon_{C_1} \otimes \mathrm{id}_{C_2}) : C_1 \otimes_K C_2 \to C_2$. -/
noncomputable def sndCoalgHom : C₁ ⊗[K] C₂ →ₗc[K] C₂ :=
  (Coalgebra.TensorProduct.lid K C₂).toCoalgHom.comp
    (CoalgHom.rTensor C₂ (Coalgebra.counitCoalgHom K C₁))

@[simp, grind =] theorem sndCoalgHom_tmul (a : C₁) (b : C₂) :
    sndCoalgHom (a ⊗ₜ[K] b) = Coalgebra.counit (R := K) a • b := by rfl

theorem fstCoalgHom_comp_commCoalgEquiv :
    fstCoalgHom.comp (commCoalgEquiv K C₁ C₂).toCoalgHom = sndCoalgHom := by
  apply CoalgHom.linearMapOfClass_injective; ext x y; simp

theorem sndCoalgHom_comp_commCoalgEquiv :
    sndCoalgHom.comp (commCoalgEquiv K C₁ C₂).toCoalgHom = fstCoalgHom := by
  apply CoalgHom.linearMapOfClass_injective; ext x y; simp

private lemma map_fst_snd_comp_comul :
    TensorProduct.map (fstCoalgHom (K := K) (C₁ := C₁) (C₂ := C₂)).toLinearMap
      (sndCoalgHom (K := K) (C₁ := C₁) (C₂ := C₂)).toLinearMap ∘ₗ
        Coalgebra.comul (R := K) (A := C₁ ⊗[K] C₂) = LinearMap.id := by
  refine TensorProduct.ext' fun x y ↦ ?_; let rx := ℛ K x; let ry := ℛ K y
  dsimp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.comul_tmul, LinearMap.id_apply]
  rw [← rx.eq, ← ry.eq]
  simp only [map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass, fstCoalgHom_tmul,
    sndCoalgHom_tmul]
  have hterm : ∀ i j,
      (Coalgebra.counit (R := K) (ry.left j) • rx.left i) ⊗ₜ[K]
          (Coalgebra.counit (R := K) (rx.right i) • ry.right j) =
        (Coalgebra.counit (R := K) (rx.right i) • rx.left i) ⊗ₜ[K]
          (Coalgebra.counit (R := K) (ry.left j) • ry.right j) := fun i j ↦ by
    rw [← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, smul_comm,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rw [Finset.sum_comm]
  simp_rw [hterm, ← TensorProduct.tmul_sum, Coalgebra.sum_counit_smul ry,
    ← TensorProduct.sum_tmul, sum_smul_counit rx]

/-- Universal product pairing $(f \otimes g) \circ \Delta_D : D \to C_1 \otimes_K C_2$. -/
noncomputable def prodCoalgHom [Coalgebra.IsCocomm K D]
    (f : D →ₗc[K] C₁) (g : D →ₗc[K] C₂) : D →ₗc[K] C₁ ⊗[K] C₂ :=
  (Coalgebra.TensorProduct.map f g).comp (Coalgebra.comulCoalgHom K D)

theorem prodCoalgHom_def [Coalgebra.IsCocomm K D] (f : D →ₗc[K] C₁) (g : D →ₗc[K] C₂) :
    prodCoalgHom f g = (Coalgebra.TensorProduct.map f g).comp (Coalgebra.comulCoalgHom K D) := by
  rfl

theorem prodCoalgHom_apply [Coalgebra.IsCocomm K D] (f : D →ₗc[K] C₁) (g : D →ₗc[K] C₂) (x : D) :
    prodCoalgHom f g x = Coalgebra.TensorProduct.map f g (Coalgebra.comul (R := K) x) := by rfl

private theorem prodCoalgHom_apply_repr [Coalgebra.IsCocomm K D]
    (f : D →ₗc[K] C₁) (g : D →ₗc[K] C₂) {x : D} {ι : Type*} (rx : Coalgebra.Repr K x ι) :
    prodCoalgHom f g x = ∑ i ∈ rx.index, f (rx.left i) ⊗ₜ[K] g (rx.right i) := by
  change Coalgebra.TensorProduct.map f g (Coalgebra.comul x) = _; rw [← rx.eq, map_sum]; rfl

@[simp, grind =] theorem fstCoalgHom_comp_prodCoalgHom [Coalgebra.IsCocomm K D]
    (f : D →ₗc[K] C₁) (g : D →ₗc[K] C₂) : fstCoalgHom.comp (prodCoalgHom f g) = f := by
  ext x; let rx := ℛ K x; rw [CoalgHom.comp_apply, prodCoalgHom_apply_repr f g rx, map_sum]
  simp only [fstCoalgHom_tmul, CoalgHomClass.counit_comp_apply, ← map_smul, ← map_sum,
    sum_smul_counit rx]

@[simp, grind =] theorem sndCoalgHom_comp_prodCoalgHom [Coalgebra.IsCocomm K D]
    (f : D →ₗc[K] C₁) (g : D →ₗc[K] C₂) : sndCoalgHom.comp (prodCoalgHom f g) = g := by
  ext x; let rx := ℛ K x; rw [CoalgHom.comp_apply, prodCoalgHom_apply_repr f g rx, map_sum]
  simp only [sndCoalgHom_tmul, CoalgHomClass.counit_comp_apply, ← map_smul, ← map_sum,
    Coalgebra.sum_counit_smul rx]

@[simp] theorem prodCoalgHom_comp_fst_snd [Coalgebra.IsCocomm K D] (h : D →ₗc[K] C₁ ⊗[K] C₂) :
    prodCoalgHom (fstCoalgHom.comp h) (sndCoalgHom.comp h) = h := by
  apply CoalgHom.ext fun x ↦ ?_
  have h1 := LinearMap.congr_fun map_fst_snd_comp_comul (h x)
  have h2 := LinearMap.congr_fun (CoalgHomClass.map_comp_comul h) x
  dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at h1 h2
  rw [CoalgHom.coe_linearMapOfClass] at h2
  rw [← h2, ← LinearMap.comp_apply, ← TensorProduct.map_comp] at h1
  exact h1

@[simp] theorem prodCoalgHom_fstCoalgHom_sndCoalgHom
    [Coalgebra.IsCocomm K C₁] [Coalgebra.IsCocomm K C₂] :
    prodCoalgHom (fstCoalgHom (K := K) (C₁ := C₁) (C₂ := C₂)) sndCoalgHom =
      CoalgHom.id K (C₁ ⊗[K] C₂) := by
  simpa using prodCoalgHom_comp_fst_snd (CoalgHom.id K (C₁ ⊗[K] C₂))

theorem prodCoalgHom_comp [Coalgebra.IsCocomm K D] [Coalgebra.IsCocomm K E]
    (f : E →ₗc[K] C₁) (g : E →ₗc[K] C₂) (h : D →ₗc[K] E) :
    (prodCoalgHom f g).comp h = prodCoalgHom (f.comp h) (g.comp h) := by
  ext x; let rx := ℛ K x
  rw [CoalgHom.comp_apply, prodCoalgHom_apply_repr f g (rx.induced h),
    prodCoalgHom_apply_repr (f.comp h) (g.comp h) rx]; rfl

theorem commCoalgEquiv_comp_prodCoalgHom [Coalgebra.IsCocomm K D]
    (f : D →ₗc[K] C₁) (g : D →ₗc[K] C₂) :
    (commCoalgEquiv K C₁ C₂).toCoalgHom.comp (prodCoalgHom f g) = prodCoalgHom g f := by
  ext x
  change TensorProduct.comm K C₁ C₂ (TensorProduct.map (f : D →ₗ[K] C₁)
    (g : D →ₗ[K] C₂) (Coalgebra.comul x)) =
    TensorProduct.map (g : D →ₗ[K] C₂) (f : D →ₗ[K] C₁) (Coalgebra.comul x)
  rw [← TensorProduct.map_comm, Coalgebra.comm_comul]

@[simp] theorem tensorMap_comp_prodCoalgHom [Coalgebra.IsCocomm K D]
    (f₁ : C₁ →ₗc[K] C₃) (f₂ : C₂ →ₗc[K] C) (g₁ : D →ₗc[K] C₁) (g₂ : D →ₗc[K] C₂) :
    (Coalgebra.TensorProduct.map f₁ f₂).comp (prodCoalgHom g₁ g₂) =
      prodCoalgHom (f₁.comp g₁) (f₂.comp g₂) := by
  ext x; let rx := ℛ K x
  rw [CoalgHom.comp_apply, prodCoalgHom_apply_repr g₁ g₂ rx,
    prodCoalgHom_apply_repr (f₁.comp g₁) (f₂.comp g₂) rx, map_sum]; rfl

theorem assoc_comp_prodCoalgHom [Coalgebra.IsCocomm K D]
    (f : D →ₗc[K] C₁) (g : D →ₗc[K] C₂) (h : D →ₗc[K] C₃) :
    (Coalgebra.TensorProduct.assoc K K C₁ C₂ C₃).toCoalgHom.comp
      (prodCoalgHom (prodCoalgHom f g) h) = prodCoalgHom f (prodCoalgHom g h) := by
  ext x; let rx := ℛ K x; let rx₁ := fun i ↦ ℛ K (rx.left i); let rx₂ := fun i ↦ ℛ K (rx.right i)
  rw [CoalgHom.comp_apply, prodCoalgHom_apply_repr (prodCoalgHom f g) h rx,
    prodCoalgHom_apply_repr f (prodCoalgHom g h) rx, map_sum]
  simp_rw [prodCoalgHom_apply_repr f g (rx₁ _), prodCoalgHom_apply_repr g h (rx₂ _),
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  let φ : D ⊗[K] (D ⊗[K] D) →ₗ[K] C₁ ⊗[K] (C₂ ⊗[K] C₃) :=
    TensorProduct.map f.toLinearMap (TensorProduct.map g.toLinearMap h.toLinearMap)
  simpa [φ, map_sum] using congr(φ $(Coalgebra.sum_tmul_tmul_eq rx rx₁ rx₂))

theorem assoc_symm_comp_prodCoalgHom [Coalgebra.IsCocomm K D]
    (f : D →ₗc[K] C₁) (g : D →ₗc[K] C₂) (h : D →ₗc[K] C₃) :
    (Coalgebra.TensorProduct.assoc K K C₁ C₂ C₃).symm.toCoalgHom.comp
      (prodCoalgHom f (prodCoalgHom g h)) = prodCoalgHom (prodCoalgHom f g) h := by
  ext x; rw [← assoc_comp_prodCoalgHom f g h]; simp

variable (K D C₁ C₂) in
/-- Universal product bijection $(D \to_{\mathrm{Coalg}} C_1 \otimes_K C_2) \simeq
(D \to_{\mathrm{Coalg}} C_1) \times (D \to_{\mathrm{Coalg}} C_2)$. -/
noncomputable def coalgHomTensorEquiv [Coalgebra.IsCocomm K D] :
    (D →ₗc[K] C₁ ⊗[K] C₂) ≃ (D →ₗc[K] C₁) × (D →ₗc[K] C₂) where
  toFun h := (fstCoalgHom.comp h, sndCoalgHom.comp h)
  invFun fg := prodCoalgHom fg.1 fg.2
  left_inv h := prodCoalgHom_comp_fst_snd h
  right_inv fg := Prod.ext (fstCoalgHom_comp_prodCoalgHom fg.1 fg.2)
    (sndCoalgHom_comp_prodCoalgHom fg.1 fg.2)

@[simp, grind =] theorem coalgHomTensorEquiv_apply [Coalgebra.IsCocomm K D]
    (h : D →ₗc[K] C₁ ⊗[K] C₂) :
    coalgHomTensorEquiv K D C₁ C₂ h = (fstCoalgHom.comp h, sndCoalgHom.comp h) := by rfl

@[simp, grind =] theorem coalgHomTensorEquiv_symm_apply [Coalgebra.IsCocomm K D]
    (fg : (D →ₗc[K] C₁) × (D →ₗc[K] C₂)) :
    (coalgHomTensorEquiv K D C₁ C₂).symm fg = prodCoalgHom fg.1 fg.2 := by rfl

/-- Left component $s_1 \coloneqq (\mathrm{id}_C \otimes \epsilon) \circ s$, written ${}^a b$. -/
noncomputable def braidLeftComp (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) : C ⊗[K] C →ₗc[K] C :=
  fstCoalgHom.comp s

theorem braidLeftComp_def (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) :
    braidLeftComp s = fstCoalgHom.comp s := by rfl

@[simp, grind =] theorem braidLeftComp_apply (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) (x : C ⊗[K] C) :
    braidLeftComp s x = fstCoalgHom (s x) := by rfl

/-- Right component $s_2 \coloneqq (\epsilon \otimes \mathrm{id}_C) \circ s$, written $a^b$. -/
noncomputable def braidRightComp (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) : C ⊗[K] C →ₗc[K] C :=
  sndCoalgHom.comp s

theorem braidRightComp_def (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) :
    braidRightComp s = sndCoalgHom.comp s := by rfl

@[simp, grind =] theorem braidRightComp_apply (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) (x : C ⊗[K] C) :
    braidRightComp s x = sndCoalgHom (s x) := by rfl

@[simp] theorem prodCoalgHom_braidLeftComp_braidRightComp [Coalgebra.IsCocomm K C]
    (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) :
    prodCoalgHom (braidLeftComp s) (braidRightComp s) = s := prodCoalgHom_comp_fst_snd s

theorem prodCoalgHom_eq_iff_braidComp [Coalgebra.IsCocomm K C]
    {s : C ⊗[K] C →ₗc[K] C ⊗[K] C} {s₁ s₂ : C ⊗[K] C →ₗc[K] C} :
    prodCoalgHom s₁ s₂ = s ↔ s₁ = braidLeftComp s ∧ s₂ = braidRightComp s := by
  rw [← (coalgHomTensorEquiv K (C ⊗[K] C) C C).injective.eq_iff, Prod.ext_iff]
  simp [braidLeftComp_def, braidRightComp_def]

theorem existsUnique_prodCoalgHom_eq [Coalgebra.IsCocomm K C] (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) :
    ∃! fg : (C ⊗[K] C →ₗc[K] C) × (C ⊗[K] C →ₗc[K] C), prodCoalgHom fg.1 fg.2 = s :=
  ⟨(braidLeftComp s, braidRightComp s), prodCoalgHom_braidLeftComp_braidRightComp s,
    fun ⟨_, _⟩ h ↦ Prod.ext_iff.mpr (prodCoalgHom_eq_iff_braidComp.mp h)⟩

end ProductStructure

/-! ### 2. Sweedler Binary Operations, Galois Maps, and Yoneda Evaluation -/

section SweedlerOps

variable {K D E C : Type*} [CommRing K]
  [AddCommGroup D] [Module K D] [Coalgebra K D] [AddCommGroup E] [Module K E] [Coalgebra K E]
  [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- Right-action Galois map $G_p(a \otimes b) \coloneqq p(a \otimes b_{(1)}) \otimes b_{(2)}$. -/
noncomputable def galoisMapP (p : C ⊗[K] C →ₗ[K] C) : C ⊗[K] C →ₗ[K] C ⊗[K] C :=
  p.rTensor C ∘ₗ (TensorProduct.assoc K C C C).symm.toLinearMap ∘ₗ
    (Coalgebra.comul (R := K) (A := C)).lTensor C

theorem galoisMapP_tmul_repr (p : C ⊗[K] C →ₗ[K] C) (a : C) {b : C} {ι : Type*}
    (rb : Coalgebra.Repr K b ι) :
    galoisMapP p (a ⊗ₜ[K] b) = ∑ i ∈ rb.index, p (a ⊗ₜ[K] rb.left i) ⊗ₜ[K] rb.right i := by
  simp [galoisMapP, ← rb.eq, TensorProduct.tmul_sum, map_sum]

/-- Right-division Galois map $G_d(a \otimes b) \coloneqq d(a \otimes b_{(2)}) \otimes b_{(1)}$. -/
noncomputable def galoisMapD (d : C ⊗[K] C →ₗ[K] C) : C ⊗[K] C →ₗ[K] C ⊗[K] C :=
  d.rTensor C ∘ₗ (TensorProduct.assoc K C C C).symm.toLinearMap ∘ₗ
    ((TensorProduct.comm K C C).toLinearMap ∘ₗ Coalgebra.comul (R := K) (A := C)).lTensor C

theorem galoisMapD_tmul_repr (d : C ⊗[K] C →ₗ[K] C) (a : C) {b : C} {ι : Type*}
    (rb : Coalgebra.Repr K b ι) :
    galoisMapD d (a ⊗ₜ[K] b) = ∑ i ∈ rb.index, d (a ⊗ₜ[K] rb.right i) ⊗ₜ[K] rb.left i := by
  simp [galoisMapD, ← rb.eq, TensorProduct.tmul_sum, map_sum]

theorem galoisMapD_eq_galoisMapP [Coalgebra.IsCocomm K C] (d : C ⊗[K] C →ₗ[K] C) :
    galoisMapD d = galoisMapP d := by rw [galoisMapD, Coalgebra.comm_comp_comul, galoisMapP]

theorem fst_comp_galoisMapP (p : C ⊗[K] C →ₗ[K] C) :
    (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap ∘ₗ galoisMapP p = p := by
  refine TensorProduct.ext' fun a b ↦ ?_; let rb := ℛ K b
  rw [LinearMap.comp_apply, galoisMapP_tmul_repr p a rb, map_sum]
  simp only [CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass, fstCoalgHom_tmul,
    ← map_smul, ← TensorProduct.tmul_smul, ← map_sum, ← TensorProduct.tmul_sum, sum_smul_counit rb]

theorem galoisMapP_injective : Function.Injective (galoisMapP (K := K) (C := C)) :=
  Function.LeftInverse.injective fst_comp_galoisMapP

theorem galoisMapP_fstCoalgHom :
    galoisMapP (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap = LinearMap.id := by
  refine TensorProduct.ext' fun a b ↦ ?_; let rb := ℛ K b; rw [galoisMapP_tmul_repr _ a rb]
  simp only [CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass, fstCoalgHom_tmul,
    TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, Coalgebra.sum_counit_smul rb,
    LinearMap.id_apply]

/-- Iterated right action $a \otimes b \mapsto m_1(m_2(a \otimes b_{(1)}) \otimes b_{(2)})$. -/
noncomputable def sweedlerRightAct (m₁ m₂ : C ⊗[K] C →ₗ[K] C) : C ⊗[K] C →ₗ[K] C :=
  m₁ ∘ₗ galoisMapP m₂

theorem sweedlerRightAct_def (m₁ m₂ : C ⊗[K] C →ₗ[K] C) :
    sweedlerRightAct m₁ m₂ = m₁ ∘ₗ galoisMapP m₂ := by rfl

theorem sweedlerRightAct_tmul_repr (m₁ m₂ : C ⊗[K] C →ₗ[K] C) (a : C) {b : C} {ι : Type*}
    (rb : Coalgebra.Repr K b ι) :
    sweedlerRightAct m₁ m₂ (a ⊗ₜ[K] b) =
      ∑ i ∈ rb.index, m₁ (m₂ (a ⊗ₜ[K] rb.left i) ⊗ₜ[K] rb.right i) := by
  rw [sweedlerRightAct, LinearMap.comp_apply, galoisMapP_tmul_repr m₂ a rb, map_sum]

theorem galoisMapP_comp (m₁ m₂ : C ⊗[K] C →ₗ[K] C) :
    galoisMapP m₁ ∘ₗ galoisMapP m₂ = galoisMapP (sweedlerRightAct m₁ m₂) := by
  refine TensorProduct.ext' fun a b ↦ ?_
  let rb := ℛ K b; let rb₁ := fun i ↦ ℛ K (rb.left i); let rb₂ := fun i ↦ ℛ K (rb.right i)
  rw [LinearMap.comp_apply, galoisMapP_tmul_repr m₂ a rb, map_sum,
    galoisMapP_tmul_repr (sweedlerRightAct m₁ m₂) a rb]
  simp_rw [galoisMapP_tmul_repr m₁ _ (rb₂ _), sweedlerRightAct_tmul_repr m₁ m₂ a (rb₁ _),
    TensorProduct.sum_tmul]
  let φ : C ⊗[K] (C ⊗[K] C) →ₗ[K] C ⊗[K] C :=
    m₁.rTensor C ∘ₗ (TensorProduct.assoc K C C C).symm.toLinearMap ∘ₗ
      m₂.rTensor (C ⊗[K] C) ∘ₗ (TensorProduct.assoc K C C (C ⊗[K] C)).symm.toLinearMap ∘ₗ
      TensorProduct.mk K C (C ⊗[K] (C ⊗[K] C)) a
  simpa [φ, map_sum] using congr(φ $(Coalgebra.sum_tmul_tmul_eq rb rb₁ rb₂)).symm

/-- Iterated right action $a \otimes b \mapsto m_1(m_2(a \otimes b_{(2)}) \otimes b_{(1)})$. -/
noncomputable def sweedlerRightDivAct (m₁ m₂ : C ⊗[K] C →ₗ[K] C) : C ⊗[K] C →ₗ[K] C :=
  m₁ ∘ₗ galoisMapD m₂

theorem sweedlerRightDivAct_def (m₁ m₂ : C ⊗[K] C →ₗ[K] C) :
    sweedlerRightDivAct m₁ m₂ = m₁ ∘ₗ galoisMapD m₂ := by rfl

theorem sweedlerRightDivAct_eq_sweedlerRightAct [Coalgebra.IsCocomm K C]
    (m₁ m₂ : C ⊗[K] C →ₗ[K] C) : sweedlerRightDivAct m₁ m₂ = sweedlerRightAct m₁ m₂ := by
  rw [sweedlerRightDivAct, galoisMapD_eq_galoisMapP, sweedlerRightAct]

theorem sweedlerRightAct_eq_fst_iff (m₁ m₂ : C ⊗[K] C →ₗ[K] C) :
    sweedlerRightAct m₁ m₂ = (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap ↔
      galoisMapP m₁ ∘ₗ galoisMapP m₂ = LinearMap.id := by
  rw [← galoisMapP_injective.eq_iff, galoisMapP_comp, galoisMapP_fstCoalgHom]

private lemma sweedlerRightAct_inv_unique {m l r : C ⊗[K] C →ₗ[K] C}
    (hl : sweedlerRightAct l m = (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap)
    (hr : sweedlerRightAct m r = (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap) :
    l = r := by
  rw [sweedlerRightAct_eq_fst_iff] at hl hr
  apply galoisMapP_injective
  calc galoisMapP l = galoisMapP l ∘ₗ (galoisMapP m ∘ₗ galoisMapP r) := by
        rw [hr, LinearMap.comp_id]
    _ = (galoisMapP l ∘ₗ galoisMapP m) ∘ₗ galoisMapP r := (LinearMap.comp_assoc _ _ _).symm
    _ = galoisMapP r := by rw [hl, LinearMap.id_comp]

/-- Coalgebra morphism upgrade of $G_p$. -/
noncomputable def galoisMapPCoalgHom [Coalgebra.IsCocomm K C]
    (p : C ⊗[K] C →ₗc[K] C) : C ⊗[K] C →ₗc[K] C ⊗[K] C :=
  (CoalgHom.rTensor C p).comp
    ((Coalgebra.TensorProduct.assoc K K C C C).symm.toCoalgHom.comp
      (CoalgHom.lTensor C (Coalgebra.comulCoalgHom K C)))

@[simp] theorem galoisMapPCoalgHom_toLinearMap [Coalgebra.IsCocomm K C] (p : C ⊗[K] C →ₗc[K] C) :
    (galoisMapPCoalgHom p : C ⊗[K] C →ₗ[K] C ⊗[K] C) = galoisMapP p.toLinearMap := by rfl

@[simp] theorem galoisMapPCoalgHom_apply [Coalgebra.IsCocomm K C] (p : C ⊗[K] C →ₗc[K] C)
    (x : C ⊗[K] C) : galoisMapPCoalgHom p x = galoisMapP p.toLinearMap x := by rfl

/-- Coalgebra morphism upgrade of $G_d$. -/
noncomputable def galoisMapDCoalgHom [Coalgebra.IsCocomm K C]
    (d : C ⊗[K] C →ₗc[K] C) : C ⊗[K] C →ₗc[K] C ⊗[K] C :=
  (CoalgHom.rTensor C d).comp
    ((Coalgebra.TensorProduct.assoc K K C C C).symm.toCoalgHom.comp
      (CoalgHom.lTensor C ((commCoalgEquiv K C C).toCoalgHom.comp
        (Coalgebra.comulCoalgHom K C))))

@[simp] theorem galoisMapDCoalgHom_toLinearMap [Coalgebra.IsCocomm K C] (d : C ⊗[K] C →ₗc[K] C) :
    (galoisMapDCoalgHom d : C ⊗[K] C →ₗ[K] C ⊗[K] C) = galoisMapD d.toLinearMap := by rfl

@[simp] theorem galoisMapDCoalgHom_apply [Coalgebra.IsCocomm K C] (d : C ⊗[K] C →ₗc[K] C)
    (x : C ⊗[K] C) : galoisMapDCoalgHom d x = galoisMapD d.toLinearMap x := by rfl

theorem galoisMapDCoalgHom_eq_galoisMapPCoalgHom [Coalgebra.IsCocomm K C]
    (d : C ⊗[K] C →ₗc[K] C) : galoisMapDCoalgHom d = galoisMapPCoalgHom d := by
  apply CoalgHom.linearMapOfClass_injective; simp [galoisMapD_eq_galoisMapP]

theorem galoisMapPCoalgHom_eq_prodCoalgHom [Coalgebra.IsCocomm K C] (p : C ⊗[K] C →ₗc[K] C) :
    galoisMapPCoalgHom p = prodCoalgHom p sndCoalgHom := by
  apply CoalgHom.linearMapOfClass_injective; refine TensorProduct.ext' fun a b ↦ ?_
  let ra := ℛ K a; let rb := ℛ K b
  change galoisMapP p.toLinearMap (a ⊗ₜ[K] b) =
    TensorProduct.map p.toLinearMap sndCoalgHom.toLinearMap (Coalgebra.comul (a ⊗ₜ[K] b))
  rw [galoisMapP_tmul_repr p.toLinearMap a rb]
  simp only [TensorProduct.comul_tmul, ← ra.eq, ← rb.eq, map_sum, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
    TensorProduct.map_tmul, CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
    sndCoalgHom_tmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [← sum_smul_counit ra]
  simp only [TensorProduct.sum_tmul, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← TensorProduct.smul_tmul', map_smul, TensorProduct.smul_tmul]

/-- Binary operation $(x, y) \mapsto m \circ (x \otimes y) \circ \Delta_D$ on
$\mathrm{Hom}_{\mathrm{Coalg}}(D, C)$. -/
noncomputable def evalCoalgOp [Coalgebra.IsCocomm K D]
    (m : C ⊗[K] C →ₗc[K] C) (x y : D →ₗc[K] C) : D →ₗc[K] C :=
  m.comp (prodCoalgHom x y)

theorem evalCoalgOp_def [Coalgebra.IsCocomm K D]
    (m : C ⊗[K] C →ₗc[K] C) (x y : D →ₗc[K] C) :
    evalCoalgOp m x y = m.comp (prodCoalgHom x y) := by rfl

@[simp] theorem evalCoalgOp_comp [Coalgebra.IsCocomm K D] [Coalgebra.IsCocomm K E]
    (m : C ⊗[K] C →ₗc[K] C) (x y : E →ₗc[K] C) (h : D →ₗc[K] E) :
    (evalCoalgOp m x y).comp h = evalCoalgOp m (x.comp h) (y.comp h) := by
  rw [evalCoalgOp_def, CoalgHom.comp_assoc, prodCoalgHom_comp, ← evalCoalgOp_def]

@[simp] theorem evalCoalgOp_fstCoalgHom [Coalgebra.IsCocomm K D] (x y : D →ₗc[K] C) :
    evalCoalgOp fstCoalgHom x y = x := by
  rw [evalCoalgOp_def, fstCoalgHom_comp_prodCoalgHom]

@[simp] theorem evalCoalgOp_sndCoalgHom [Coalgebra.IsCocomm K D] (x y : D →ₗc[K] C) :
    evalCoalgOp sndCoalgHom x y = y := by
  rw [evalCoalgOp_def, sndCoalgHom_comp_prodCoalgHom]

@[simp] theorem evalCoalgOp_fst_snd [Coalgebra.IsCocomm K C] (m : C ⊗[K] C →ₗc[K] C) :
    evalCoalgOp m fstCoalgHom sndCoalgHom = m := by
  rw [evalCoalgOp_def, prodCoalgHom_fstCoalgHom_sndCoalgHom, CoalgHom.comp_id]

theorem sweedlerRightAct_coalgHom_eq [Coalgebra.IsCocomm K C] (m₁ m₂ : C ⊗[K] C →ₗc[K] C) :
    sweedlerRightAct m₁.toLinearMap m₂.toLinearMap =
      (evalCoalgOp m₁ (evalCoalgOp m₂ fstCoalgHom sndCoalgHom) sndCoalgHom).toLinearMap := by
  rw [sweedlerRightAct_def, evalCoalgOp_def, evalCoalgOp_def,
    prodCoalgHom_fstCoalgHom_sndCoalgHom, CoalgHom.comp_id, ← galoisMapPCoalgHom_eq_prodCoalgHom]
  rfl

end SweedlerOps

/-! ### 3. Left Non-Degenerate Coalgebra Endomorphisms -/

section LeftNondegenerate

variable {K C : Type*} [CommRing K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- Definition 1.1: $s$ is left non-degenerate with witness $p$
($a \cdot b \coloneqq p(a \otimes b)$) if $a^{b_{(1)}} \cdot b_{(2)} = (a \cdot b_{(1)})^{b_{(2)}}
= \epsilon(b) a$. -/
def IsLeftNondegenerateFor (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) (p : C ⊗[K] C →ₗ[K] C) : Prop :=
  sweedlerRightAct p (braidRightComp s).toLinearMap =
      (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap ∧
    sweedlerRightAct (braidRightComp s).toLinearMap p =
      (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap

@[simp, grind =] theorem isLeftNondegenerateFor_iff
    (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) (p : C ⊗[K] C →ₗ[K] C) :
    IsLeftNondegenerateFor s p ↔
      sweedlerRightAct p (braidRightComp s).toLinearMap =
          (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap ∧
        sweedlerRightAct (braidRightComp s).toLinearMap p =
          (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap := by rfl

theorem isLeftNondegenerateFor_iff_galoisMapP
    (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) (p : C ⊗[K] C →ₗ[K] C) :
    IsLeftNondegenerateFor s p ↔
      galoisMapP p ∘ₗ galoisMapP (braidRightComp s).toLinearMap = LinearMap.id ∧
        galoisMapP (braidRightComp s).toLinearMap ∘ₗ galoisMapP p = LinearMap.id := by
  rw [isLeftNondegenerateFor_iff, sweedlerRightAct_eq_fst_iff, sweedlerRightAct_eq_fst_iff]

theorem IsLeftNondegenerateFor.unique {s : C ⊗[K] C →ₗc[K] C ⊗[K] C}
    {p₁ p₂ : C ⊗[K] C →ₗ[K] C}
    (hp₁ : IsLeftNondegenerateFor s p₁) (hp₂ : IsLeftNondegenerateFor s p₂) : p₁ = p₂ :=
  sweedlerRightAct_inv_unique hp₁.1 hp₂.2

/-- Definition 1.1: $s \in \mathrm{End}_{\mathrm{Coalg}}(C \otimes_K C)$ is left non-degenerate. -/
def IsLeftNondegenerate (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) : Prop :=
  ∃ p : C ⊗[K] C →ₗ[K] C, IsLeftNondegenerateFor s p

@[simp, grind =] theorem isLeftNondegenerate_iff (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) :
    IsLeftNondegenerate s ↔ ∃ p : C ⊗[K] C →ₗ[K] C, IsLeftNondegenerateFor s p := by rfl

/-- Associated right-division linear map
$\mathfrak{d}(a \otimes b) = {}^{b \cdot a_{(1)}} a_{(2)}$. -/
noncomputable def leftNondegenDLinear
    (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) (p : C ⊗[K] C →ₗ[K] C) : C ⊗[K] C →ₗ[K] C :=
  (braidLeftComp s).toLinearMap ∘ₗ galoisMapP p ∘ₗ (TensorProduct.comm K C C).toLinearMap

section CocommLeftNondegenerate

variable [Coalgebra.IsCocomm K C]

private lemma invGaloisCoalgHom_eq {m : C ⊗[K] C →ₗc[K] C}
    (hm : Function.Bijective (galoisMapP m.toLinearMap)) :
    let e := CoalgEquiv.ofBijective (f := galoisMapPCoalgHom m) hm
    e.symm.toCoalgHom = galoisMapPCoalgHom (fstCoalgHom.comp e.symm.toCoalgHom) := by
  intro e
  have hsnd_e : sndCoalgHom.comp e.toCoalgHom = sndCoalgHom := by
    change sndCoalgHom.comp (galoisMapPCoalgHom m) = sndCoalgHom
    rw [galoisMapPCoalgHom_eq_prodCoalgHom, sndCoalgHom_comp_prodCoalgHom]
  have hsnd_symm : sndCoalgHom.comp e.symm.toCoalgHom = sndCoalgHom := by
    conv_lhs => rw [← hsnd_e]
    rw [CoalgHom.comp_assoc,
      show e.toCoalgHom.comp e.symm.toCoalgHom = CoalgHom.id K (C ⊗[K] C) from
        CoalgHom.ext e.apply_symm_apply,
      CoalgHom.comp_id]
  rw [galoisMapPCoalgHom_eq_prodCoalgHom]
  conv_lhs => rw [← prodCoalgHom_comp_fst_snd e.symm.toCoalgHom, hsnd_symm]

private lemma isLeftNondegenerateFor_invGalois {s : C ⊗[K] C →ₗc[K] C ⊗[K] C}
    (hm : Function.Bijective (galoisMapP (braidRightComp s).toLinearMap)) :
    let e := CoalgEquiv.ofBijective (f := galoisMapPCoalgHom (braidRightComp s)) hm
    IsLeftNondegenerateFor s (fstCoalgHom.comp e.symm.toCoalgHom).toLinearMap := by
  intro e; rw [isLeftNondegenerateFor_iff_galoisMapP]
  have heq : galoisMapP (fstCoalgHom.comp e.symm.toCoalgHom).toLinearMap =
      e.symm.toCoalgHom.toLinearMap := by
    change (galoisMapPCoalgHom (fstCoalgHom.comp e.symm.toCoalgHom)).toLinearMap = _
    rw [← invGaloisCoalgHom_eq hm]
  rw [heq]; exact ⟨LinearMap.ext e.symm_apply_apply, LinearMap.ext e.apply_symm_apply⟩

theorem isLeftNondegenerate_iff_bijective_galoisMapP (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) :
    IsLeftNondegenerate s ↔ Function.Bijective (galoisMapP (braidRightComp s).toLinearMap) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hL, hR⟩ := (isLeftNondegenerateFor_iff_galoisMapP s p).mp hp
    exact ⟨Function.LeftInverse.injective (g := galoisMapP p) (LinearMap.congr_fun hL),
      Function.RightInverse.surjective (g := galoisMapP p) (LinearMap.congr_fun hR)⟩
  · intro hm; exact (isLeftNondegenerate_iff s).mpr ⟨_, isLeftNondegenerateFor_invGalois hm⟩

/-- Unique coalgebra morphism $\mathfrak{p}$ witnessing left non-degeneracy of $s$. -/
noncomputable def leftNondegenP {s : C ⊗[K] C →ₗc[K] C ⊗[K] C}
    (hs : IsLeftNondegenerate s) : C ⊗[K] C →ₗc[K] C :=
  fstCoalgHom.comp
    (CoalgEquiv.ofBijective (f := galoisMapPCoalgHom (braidRightComp s))
      ((isLeftNondegenerate_iff_bijective_galoisMapP s).mp hs)).symm.toCoalgHom

theorem isLeftNondegenerateFor_leftNondegenP {s : C ⊗[K] C →ₗc[K] C ⊗[K] C}
    (hs : IsLeftNondegenerate s) : IsLeftNondegenerateFor s (leftNondegenP hs).toLinearMap :=
  isLeftNondegenerateFor_invGalois ((isLeftNondegenerate_iff_bijective_galoisMapP s).mp hs)

theorem IsLeftNondegenerateFor.eq_leftNondegenP {s : C ⊗[K] C →ₗc[K] C ⊗[K] C}
    {p : C ⊗[K] C →ₗ[K] C} (hp : IsLeftNondegenerateFor s p) :
    p = (leftNondegenP ((isLeftNondegenerate_iff s).mpr ⟨p, hp⟩)).toLinearMap :=
  hp.unique (isLeftNondegenerateFor_leftNondegenP _)

/-- Associated coalgebra morphism $\mathfrak{d}(a \otimes b) = {}^{b \cdot a_{(1)}} a_{(2)}$. -/
noncomputable def leftNondegenD {s : C ⊗[K] C →ₗc[K] C ⊗[K] C}
    (hs : IsLeftNondegenerate s) : C ⊗[K] C →ₗc[K] C :=
  (braidLeftComp s).comp
    ((galoisMapPCoalgHom (leftNondegenP hs)).comp (commCoalgEquiv K C C).toCoalgHom)

theorem leftNondegenD_def {s : C ⊗[K] C →ₗc[K] C ⊗[K] C} (hs : IsLeftNondegenerate s) :
    leftNondegenD hs = (braidLeftComp s).comp
      ((galoisMapPCoalgHom (leftNondegenP hs)).comp (commCoalgEquiv K C C).toCoalgHom) := by rfl

@[simp] theorem leftNondegenD_toLinearMap {s : C ⊗[K] C →ₗc[K] C ⊗[K] C}
    (hs : IsLeftNondegenerate s) :
    (leftNondegenD hs : C ⊗[K] C →ₗ[K] C) = leftNondegenDLinear s (leftNondegenP hs).toLinearMap :=
  by rfl

theorem evalCoalgOp_leftNondegenD {D : Type*} [AddCommGroup D] [Module K D] [Coalgebra K D]
    [Coalgebra.IsCocomm K D] {s : C ⊗[K] C →ₗc[K] C ⊗[K] C} (hs : IsLeftNondegenerate s)
    (x y : D →ₗc[K] C) :
    evalCoalgOp (leftNondegenD hs) x y =
      evalCoalgOp (braidLeftComp s) (evalCoalgOp (leftNondegenP hs) y x) x := by
  rw [evalCoalgOp_def, leftNondegenD_def, CoalgHom.comp_assoc, CoalgHom.comp_assoc,
    commCoalgEquiv_comp_prodCoalgHom, galoisMapPCoalgHom_eq_prodCoalgHom, prodCoalgHom_comp,
    sndCoalgHom_comp_prodCoalgHom]; rfl

theorem IsLeftNondegenerate.eq_galoisMapD_comp {s : C ⊗[K] C →ₗc[K] C ⊗[K] C}
    (hs : IsLeftNondegenerate s) :
    s = (galoisMapDCoalgHom (leftNondegenD hs)).comp
      ((commCoalgEquiv K C C).toCoalgHom.comp (galoisMapPCoalgHom (braidRightComp s))) := by
  have hp := (isLeftNondegenerateFor_iff_galoisMapP s (leftNondegenP hs).toLinearMap).mp
    (isLeftNondegenerateFor_leftNondegenP hs)
  have hcancel : (galoisMapPCoalgHom (leftNondegenP hs)).comp
      (galoisMapPCoalgHom (braidRightComp s)) = CoalgHom.id K (C ⊗[K] C) := by
    apply CoalgHom.linearMapOfClass_injective; simpa using hp.1
  rw [galoisMapDCoalgHom_eq_galoisMapPCoalgHom, galoisMapPCoalgHom_eq_prodCoalgHom,
    galoisMapPCoalgHom_eq_prodCoalgHom (braidRightComp s), commCoalgEquiv_comp_prodCoalgHom,
    prodCoalgHom_comp, sndCoalgHom_comp_prodCoalgHom]
  conv_lhs => rw [← prodCoalgHom_braidLeftComp_braidRightComp s]
  congr 1; rw [← evalCoalgOp_def, evalCoalgOp_leftNondegenD]
  have hcan' : evalCoalgOp (leftNondegenP hs) (braidRightComp s)
      (sndCoalgHom (K := K) (C₁ := C) (C₂ := C)) = fstCoalgHom := by
    rw [evalCoalgOp_def, ← galoisMapPCoalgHom_eq_prodCoalgHom,
      ← fstCoalgHom_comp_prodCoalgHom (leftNondegenP hs) sndCoalgHom,
      ← galoisMapPCoalgHom_eq_prodCoalgHom, CoalgHom.comp_assoc, hcancel, CoalgHom.comp_id]
  rw [hcan', evalCoalgOp_fst_snd]

end CocommLeftNondegenerate

end LeftNondegenerate

/-! ### 4. Linear and Set-Theoretic Type Solutions of the Braid Equation -/

section BraidEquation

variable {K C : Type*} [CommRing K] [AddCommGroup C] [Module K C]

/-- Action $s_{12} \coloneqq s \otimes \mathrm{id}_C$ on $(C \otimes_K C) \otimes_K C$. -/
noncomputable def braidMap12 (s : C ⊗[K] C →ₗ[K] C ⊗[K] C) :
    (C ⊗[K] C) ⊗[K] C →ₗ[K] (C ⊗[K] C) ⊗[K] C := s.rTensor C

theorem braidMap12_def (s : C ⊗[K] C →ₗ[K] C ⊗[K] C) : braidMap12 s = s.rTensor C := by rfl

@[simp, grind =] theorem braidMap12_tmul (s : C ⊗[K] C →ₗ[K] C ⊗[K] C) (x : C ⊗[K] C) (c : C) :
    braidMap12 s (x ⊗ₜ[K] c) = s x ⊗ₜ[K] c := by rfl

/-- Action $s_{23} \coloneqq \alpha^{-1} \circ (\mathrm{id}_C \otimes s) \circ \alpha$. -/
noncomputable def braidMap23 (s : C ⊗[K] C →ₗ[K] C ⊗[K] C) :
    (C ⊗[K] C) ⊗[K] C →ₗ[K] (C ⊗[K] C) ⊗[K] C :=
  (TensorProduct.assoc K C C C).symm.toLinearMap ∘ₗ s.lTensor C ∘ₗ
    (TensorProduct.assoc K C C C).toLinearMap

theorem braidMap23_def (s : C ⊗[K] C →ₗ[K] C ⊗[K] C) :
    braidMap23 s = (TensorProduct.assoc K C C C).symm.toLinearMap ∘ₗ s.lTensor C ∘ₗ
      (TensorProduct.assoc K C C C).toLinearMap := by rfl

@[simp, grind =] theorem braidMap23_tmul_tmul (s : C ⊗[K] C →ₗ[K] C ⊗[K] C) (a b c : C) :
    braidMap23 s ((a ⊗ₜ[K] b) ⊗ₜ[K] c) =
      (TensorProduct.assoc K C C C).symm (a ⊗ₜ[K] s (b ⊗ₜ[K] c)) := by rfl

/-- Definition 1.2: $s_{12} \circ s_{23} \circ s_{12} = s_{23} \circ s_{12} \circ s_{23}$. -/
def IsBraidSolution (s : C ⊗[K] C →ₗ[K] C ⊗[K] C) : Prop :=
  braidMap12 s ∘ₗ braidMap23 s ∘ₗ braidMap12 s = braidMap23 s ∘ₗ braidMap12 s ∘ₗ braidMap23 s

@[simp, grind =] theorem isBraidSolution_iff (s : C ⊗[K] C →ₗ[K] C ⊗[K] C) :
    IsBraidSolution s ↔
      braidMap12 s ∘ₗ braidMap23 s ∘ₗ braidMap12 s =
        braidMap23 s ∘ₗ braidMap12 s ∘ₗ braidMap23 s := by rfl

/-- Definition 1.2: a coalgebra endomorphism $s$ is a set-theoretic type braid solution. -/
def IsSetTheoreticBraidSolution [Coalgebra K C] (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) : Prop :=
  IsBraidSolution s.toLinearMap

@[simp, grind =] theorem isSetTheoreticBraidSolution_iff [Coalgebra K C]
    (s : C ⊗[K] C →ₗc[K] C ⊗[K] C) :
    IsSetTheoreticBraidSolution s ↔ IsBraidSolution s.toLinearMap := by rfl

end BraidEquation

/-! ### 5. Regular $q$-Magma Coalgebras, $q$-Cycle Coalgebras, and Cycle Coalgebras -/

section QCycleDefs

variable {K C : Type*} [CommRing K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- Definition 1.3: coalgebra morphisms $(e, u)$ witness regularity of $(C, p, d)$. -/
def IsRegularQMagmaFor (p d expMap subMap : C ⊗[K] C →ₗc[K] C) : Prop :=
  (sweedlerRightAct p.toLinearMap expMap.toLinearMap =
      (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap ∧
    sweedlerRightAct expMap.toLinearMap p.toLinearMap =
      (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap) ∧
  (sweedlerRightDivAct d.toLinearMap subMap.toLinearMap =
      (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap ∧
    sweedlerRightDivAct subMap.toLinearMap d.toLinearMap =
      (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap)

@[simp, grind =] theorem isRegularQMagmaFor_iff (p d expMap subMap : C ⊗[K] C →ₗc[K] C) :
    IsRegularQMagmaFor p d expMap subMap ↔
      (sweedlerRightAct p.toLinearMap expMap.toLinearMap =
          (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap ∧
        sweedlerRightAct expMap.toLinearMap p.toLinearMap =
          (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap) ∧
      (sweedlerRightDivAct d.toLinearMap subMap.toLinearMap =
          (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap ∧
        sweedlerRightDivAct subMap.toLinearMap d.toLinearMap =
          (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap) := by rfl

/-- Definition 1.3: $(C, \mathfrak{p}, \mathfrak{d})$ is a regular $q$-magma coalgebra over $C$. -/
def IsRegularQMagmaCoalgebra (p d : C ⊗[K] C →ₗc[K] C) : Prop :=
  ∃ expMap subMap : C ⊗[K] C →ₗc[K] C, IsRegularQMagmaFor p d expMap subMap

@[simp, grind =] theorem isRegularQMagmaCoalgebra_iff (p d : C ⊗[K] C →ₗc[K] C) :
    IsRegularQMagmaCoalgebra p d ↔
      ∃ expMap subMap : C ⊗[K] C →ₗc[K] C, IsRegularQMagmaFor p d expMap subMap := by rfl

theorem IsRegularQMagmaFor.expMap_unique {p d e₁ s₁ e₂ s₂ : C ⊗[K] C →ₗc[K] C}
    (h₁ : IsRegularQMagmaFor p d e₁ s₁) (h₂ : IsRegularQMagmaFor p d e₂ s₂) : e₁ = e₂ :=
  CoalgHom.linearMapOfClass_injective (sweedlerRightAct_inv_unique h₂.1.2 h₁.1.1).symm

theorem IsRegularQMagmaFor.subMap_unique [Coalgebra.IsCocomm K C]
    {p d e₁ s₁ e₂ s₂ : C ⊗[K] C →ₗc[K] C}
    (h₁ : IsRegularQMagmaFor p d e₁ s₁) (h₂ : IsRegularQMagmaFor p d e₂ s₂) : s₁ = s₂ := by
  have hd₁ := h₁.2.1; have hd₂ := h₂.2.2
  rw [sweedlerRightDivAct_eq_sweedlerRightAct] at hd₁ hd₂
  exact CoalgHom.linearMapOfClass_injective (sweedlerRightAct_inv_unique hd₂ hd₁).symm

/-- Unique exponent coalgebra morphism $a \otimes b \mapsto a^b$. -/
noncomputable def regExpMap {p d : C ⊗[K] C →ₗc[K] C}
    (hreg : IsRegularQMagmaCoalgebra p d) : C ⊗[K] C →ₗc[K] C := hreg.choose

/-- Unique subscript coalgebra morphism $a \otimes b \mapsto a_b$. -/
noncomputable def regSubMap {p d : C ⊗[K] C →ₗc[K] C}
    (hreg : IsRegularQMagmaCoalgebra p d) : C ⊗[K] C →ₗc[K] C := hreg.choose_spec.choose

theorem isRegularQMagmaFor_regExpMap_regSubMap {p d : C ⊗[K] C →ₗc[K] C}
    (hreg : IsRegularQMagmaCoalgebra p d) :
    IsRegularQMagmaFor p d (regExpMap hreg) (regSubMap hreg) := hreg.choose_spec.choose_spec

private lemma exists_sweedlerRightAct_coalgInv_iff [Coalgebra.IsCocomm K C]
    (m : C ⊗[K] C →ₗc[K] C) :
    (∃ e : C ⊗[K] C →ₗc[K] C,
        sweedlerRightAct m.toLinearMap e.toLinearMap =
          (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap ∧
        sweedlerRightAct e.toLinearMap m.toLinearMap =
          (fstCoalgHom (K := K) (C₁ := C) (C₂ := C)).toLinearMap) ↔
      Function.Bijective (galoisMapP m.toLinearMap) := by
  constructor
  · rintro ⟨e, hL, hR⟩
    rw [sweedlerRightAct_eq_fst_iff] at hL hR
    exact ⟨Function.LeftInverse.injective (g := galoisMapP e.toLinearMap) (LinearMap.congr_fun hR),
      Function.RightInverse.surjective (g := galoisMapP e.toLinearMap) (LinearMap.congr_fun hL)⟩
  · intro hm
    let em := CoalgEquiv.ofBijective (f := galoisMapPCoalgHom m) hm
    have hem : galoisMapP (fstCoalgHom.comp em.symm.toCoalgHom).toLinearMap =
        em.symm.toCoalgHom.toLinearMap := by
      change (galoisMapPCoalgHom (fstCoalgHom.comp em.symm.toCoalgHom)).toLinearMap = _
      rw [← invGaloisCoalgHom_eq hm]
    refine ⟨fstCoalgHom.comp em.symm.toCoalgHom, ?_, ?_⟩
    · rw [sweedlerRightAct_eq_fst_iff, hem]; exact LinearMap.ext em.apply_symm_apply
    · rw [sweedlerRightAct_eq_fst_iff, hem]; exact LinearMap.ext em.symm_apply_apply

/-- Remark 1.4: $(C, p, d)$ is regular iff $G_p$ and $G_d$ are bijective. -/
theorem isRegularQMagmaCoalgebra_iff_bijective [Coalgebra.IsCocomm K C]
    (p d : C ⊗[K] C →ₗc[K] C) :
    IsRegularQMagmaCoalgebra p d ↔
      Function.Bijective (galoisMapP p.toLinearMap) ∧
        Function.Bijective (galoisMapD d.toLinearMap) := by
  rw [isRegularQMagmaCoalgebra_iff, galoisMapD_eq_galoisMapP,
    ← exists_sweedlerRightAct_coalgInv_iff p, ← exists_sweedlerRightAct_coalgInv_iff d]
  simp only [isRegularQMagmaFor_iff, sweedlerRightDivAct_eq_sweedlerRightAct]
  exact ⟨fun ⟨e, u, hp, hd⟩ ↦ ⟨⟨e, hp⟩, ⟨u, hd⟩⟩, fun ⟨⟨e, hp⟩, ⟨u, hd⟩⟩ ↦ ⟨e, u, hp, hd⟩⟩

/-- Ternary Sweedler operation $(a \otimes b) \otimes c \mapsto
m_2(m_1(a \otimes b_{(1)}) \otimes m_3(c \otimes b_{(2)}))$. -/
noncomputable def sweedlerTernaryLHS (m₁ m₂ m₃ : C ⊗[K] C →ₗ[K] C) :
    (C ⊗[K] C) ⊗[K] C →ₗ[K] C :=
  m₂ ∘ₗ TensorProduct.map m₁ m₃ ∘ₗ
    (TensorProduct.tensorTensorTensorComm K C C C C).toLinearMap ∘ₗ
    (Coalgebra.comul (R := K) (A := C)).lTensor (C ⊗[K] C) ∘ₗ
    (TensorProduct.rightComm K C C C).toLinearMap

theorem sweedlerTernaryLHS_tmul_repr (m₁ m₂ m₃ : C ⊗[K] C →ₗ[K] C)
    (a : C) {b : C} (c : C) {ι : Type*} (rb : Coalgebra.Repr K b ι) :
    sweedlerTernaryLHS m₁ m₂ m₃ ((a ⊗ₜ[K] b) ⊗ₜ[K] c) =
      ∑ i ∈ rb.index, m₂ (m₁ (a ⊗ₜ[K] rb.left i) ⊗ₜ[K] m₃ (c ⊗ₜ[K] rb.right i)) := by
  simp [sweedlerTernaryLHS, ← rb.eq, TensorProduct.tmul_sum, map_sum]

/-- Ternary Sweedler operation $(a \otimes b) \otimes c \mapsto
m_2(m_1(a \otimes c_{(2)}) \otimes m_3(b \otimes c_{(1)}))$. -/
noncomputable def sweedlerTernaryRHS (m₁ m₂ m₃ : C ⊗[K] C →ₗ[K] C) :
    (C ⊗[K] C) ⊗[K] C →ₗ[K] C :=
  m₂ ∘ₗ TensorProduct.map m₁ m₃ ∘ₗ
    (TensorProduct.tensorTensorTensorComm K C C C C).toLinearMap ∘ₗ
    ((TensorProduct.comm K C C).toLinearMap ∘ₗ
      Coalgebra.comul (R := K) (A := C)).lTensor (C ⊗[K] C)

theorem sweedlerTernaryRHS_tmul_repr (m₁ m₂ m₃ : C ⊗[K] C →ₗ[K] C)
    (a b : C) {c : C} {ι : Type*} (rc : Coalgebra.Repr K c ι) :
    sweedlerTernaryRHS m₁ m₂ m₃ ((a ⊗ₜ[K] b) ⊗ₜ[K] c) =
      ∑ i ∈ rc.index, m₂ (m₁ (a ⊗ₜ[K] rc.right i) ⊗ₜ[K] m₃ (b ⊗ₜ[K] rc.left i)) := by
  simp [sweedlerTernaryRHS, ← rc.eq, TensorProduct.tmul_sum, map_sum]

/-- Definition 1.3 (1–3): the three defining $q$-cycle equations for $(p, d)$. -/
def SatisfiesQCycleEqs (p d : C ⊗[K] C →ₗc[K] C) : Prop :=
  sweedlerTernaryLHS p.toLinearMap p.toLinearMap d.toLinearMap =
      sweedlerTernaryRHS p.toLinearMap p.toLinearMap p.toLinearMap ∧
    sweedlerTernaryLHS p.toLinearMap d.toLinearMap p.toLinearMap =
      sweedlerTernaryRHS d.toLinearMap p.toLinearMap d.toLinearMap ∧
    sweedlerTernaryLHS d.toLinearMap d.toLinearMap d.toLinearMap =
      sweedlerTernaryRHS d.toLinearMap d.toLinearMap p.toLinearMap

@[simp, grind =] theorem satisfiesQCycleEqs_iff (p d : C ⊗[K] C →ₗc[K] C) :
    SatisfiesQCycleEqs p d ↔
      sweedlerTernaryLHS p.toLinearMap p.toLinearMap d.toLinearMap =
          sweedlerTernaryRHS p.toLinearMap p.toLinearMap p.toLinearMap ∧
        sweedlerTernaryLHS p.toLinearMap d.toLinearMap p.toLinearMap =
          sweedlerTernaryRHS d.toLinearMap p.toLinearMap d.toLinearMap ∧
        sweedlerTernaryLHS d.toLinearMap d.toLinearMap d.toLinearMap =
          sweedlerTernaryRHS d.toLinearMap d.toLinearMap p.toLinearMap := by rfl

/-- Definition 1.3: $(C, \mathfrak{p}, \mathfrak{d})$ is a $q$-cycle coalgebra. -/
def IsQCycleCoalgebra (p d : C ⊗[K] C →ₗc[K] C) : Prop :=
  IsRegularQMagmaCoalgebra p d ∧ SatisfiesQCycleEqs p d

@[simp, grind =] theorem isQCycleCoalgebra_iff (p d : C ⊗[K] C →ₗc[K] C) :
    IsQCycleCoalgebra p d ↔ IsRegularQMagmaCoalgebra p d ∧ SatisfiesQCycleEqs p d := by rfl

/-- Definition 1.6: $(C, \mathfrak{p})$ is a regular magma coalgebra. -/
def IsRegularMagmaCoalgebra (p : C ⊗[K] C →ₗc[K] C) : Prop := IsRegularQMagmaCoalgebra p p

@[simp, grind =] theorem isRegularMagmaCoalgebra_iff (p : C ⊗[K] C →ₗc[K] C) :
    IsRegularMagmaCoalgebra p ↔ IsRegularQMagmaCoalgebra p p := by rfl

/-- Definition 1.6: single cycle coalgebra identity. -/
def SatisfiesCycleEq (p : C ⊗[K] C →ₗc[K] C) : Prop :=
  sweedlerTernaryLHS p.toLinearMap p.toLinearMap p.toLinearMap =
    sweedlerTernaryRHS p.toLinearMap p.toLinearMap p.toLinearMap

@[simp, grind =] theorem satisfiesCycleEq_iff (p : C ⊗[K] C →ₗc[K] C) :
    SatisfiesCycleEq p ↔
      sweedlerTernaryLHS p.toLinearMap p.toLinearMap p.toLinearMap =
        sweedlerTernaryRHS p.toLinearMap p.toLinearMap p.toLinearMap := by rfl

@[grind =] theorem satisfiesQCycleEqs_self_iff (p : C ⊗[K] C →ₗc[K] C) :
    SatisfiesQCycleEqs p p ↔ SatisfiesCycleEq p := by
  simp [SatisfiesQCycleEqs, SatisfiesCycleEq]

/-- Definition 1.6: $(C, \mathfrak{p})$ is a cycle coalgebra. -/
def IsCycleCoalgebra (p : C ⊗[K] C →ₗc[K] C) : Prop := IsQCycleCoalgebra p p

theorem isCycleCoalgebra_iff_isQCycleCoalgebra (p : C ⊗[K] C →ₗc[K] C) :
    IsCycleCoalgebra p ↔ IsQCycleCoalgebra p p := by rfl

@[simp, grind =] theorem isCycleCoalgebra_iff (p : C ⊗[K] C →ₗc[K] C) :
    IsCycleCoalgebra p ↔ IsRegularMagmaCoalgebra p ∧ SatisfiesCycleEq p := by
  simp [IsCycleCoalgebra, IsRegularMagmaCoalgebra]

end QCycleDefs

end Papers.arxiv_2107_08340
