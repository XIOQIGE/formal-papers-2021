module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Characteristic Symbols and Tensor Foundations for Lohe Tensor Models

This module formalizes the finite-dimensional tensor infrastructure and monoid of characteristic
symbols for Lohe tensor (LT) models from Seung-Yeal Ha, Dohyun Kim, and Hansol Park,
*An algebraic approach for the weak coupling of multiple Lohe tensor models* (`arXiv:2112.14272v1`).

## Main declarations

- **Multi-indices (`TensorIdx`)**:
  `TensorIdx`, `TensorIdx.ext`, `TensorIdx.cast`, `TensorIdx.appendEquiv`, `TensorIdx.finEquiv`,
  `TensorIdx.prodFinEquiv`, `TensorIdx.nonempty_iff_forall_pos`.
- **Complex rank-`m` tensor spaces (`TensorSpace`)**:
  `TensorSpace`, `TensorSpace.cast`, `TensorSpace.tensorProd`, `TensorSpace.inner_tensorProd`,
  `TensorSpace.norm_tensorProd`, `TensorSpace.tensorProd_assoc`, `TensorSpace.tensorOne`,
  `TensorSpace.norm_tensorOne`, `TensorSpace.tensorProd_one_left`,
  `TensorSpace.tensorProd_one_right`, `TensorSpace.conj`, `TensorSpace.IsRealTensor`,
  `TensorSpace.IsRealTensor.tensorProd`, `TensorSpace.rankZeroEquiv`, `TensorSpace.rankOneEquiv`,
  `TensorSpace.rankTwoEquiv`.
- **Block skew-Hermitian natural frequency tensors (`NatFreqTensor`)**:
  `NatFreqTensor`, `NatFreqTensor.IsRealFreq`, `NatFreqTensor.apply`,
  `NatFreqTensor.toContinuousLinearMap`, `NatFreqTensor.re_inner_apply_self_eq_zero`,
  `NatFreqTensor.cast`, `NatFreqTensor.fuseFreq`, `NatFreqTensor.fuseFreq_apply_tensorProd`,
  `NatFreqTensor.fuseFreq_assoc`, `NatFreqTensor.fuseFreq_zero_left`,
  `NatFreqTensor.fuseFreq_zero_right`, `NatFreqTensor.IsRealFreq.fuseFreq`.
- **Coupling strength tensors (`CouplingTensor`)**:
  `CouplingTensor`, `onesVec`, `CouplingTensor.cast`, `fuseCoupling`,
  `fuseCoupling_eq_kronecker`, `fuseCoupling_assoc`, `fuseCoupling_zero_left`,
  `fuseCoupling_zero_right`.
- **Characteristic symbols and monoid structure (`CharSymbol`)**:
  `CharSymbol`, `CharSymbol.ext`, `CharSymbol.rank`, `CharSymbol.IsNormalized`,
  `CharSymbol.IsReal`, `CharSymbol.identity`, `CharSymbol.fuse`,
  `CharSymbol.eq_one_of_isTwoSidedIdentity`, `CharSymbol.IsReal.fuse`,
  `CharSymbol.IsReal.listProd`, `CharSymbol.IsNormalized.fuse`.

## Source correspondence

- Section 1 & Section 3.1:
  `TensorIdx`, `TensorSpace`, `NatFreqTensor`, `CouplingTensor`, `CharSymbol`, `CharSymbol.rank`,
  `CharSymbol.IsNormalized`.
- Section 4.2:
  `TensorSpace.tensorProd`, `NatFreqTensor.fuseFreq`, `fuseCoupling`, `fuseCoupling_eq_kronecker`,
  `CharSymbol.fuse`.
- Section 5.1:
  `fuseCoupling_assoc`, `NatFreqTensor.fuseFreq_assoc`, `CharSymbol.identity`,
  `CharSymbol.eq_one_of_isTwoSidedIdentity`, and the `Monoid (CharSymbol N)` instance.
- Section 6.0 (`\label{D3.3}` real symbols):
  `TensorSpace.IsRealTensor`, `NatFreqTensor.IsRealFreq`, `CharSymbol.IsReal`,
  `CharSymbol.IsReal.fuse`, `CharSymbol.IsReal.listProd`.

## Source discrepancy notes

- **Section 3.1 (Definition 3.3)**: The union `\mathfrak{D} := \bigcup_{m=1}^\infty
  \mathfrak{D}_m` omits rank `m = 0` (needed for the Kuramoto model in Section 3.2 and the monoid
  identity `\mathfrak{C}_e` in Proposition 5.3), and writes `\{T_j^0\} \in \mathbb{C}^{\mathbf{d}}`
  instead of unit-norm `N`-tuples `(\mathbb{C}^{\mathbf{d}})^N`; also `\label{D3.3}` is duplicated
  on the later real-symbol definition in Section 6.0. Here `CharSymbol` allows `size = []` (`m = 0`)
  and bundles `init : Fin N → TensorSpace size` with `init_norm`.
- **Section 4.2 (Definition 4.1(iii))**: The Kronecker-delta formula writes `\kappa^2_{j_*}`
  instead of `\kappa^2_{k_*}` in the second summand; `fuseCoupling_eq_kronecker` uses the
  matching index `k_*`.
- **Section 5.1 (proofs of Lemma 5.1 & Lemma 5.2)**: In Lemma 5.1, the middle term writes
  `\delta_{j_*, \mathbf{1}_{m_2}}` instead of `\delta_{k_*, \mathbf{1}_{m_3}}`. In Lemma 5.2, the
  proof displays `A^1 \star_\mathrm{F} A^2` as an entrywise Kronecker product rather than the
  Kronecker sum of Definition 4.1(ii). Both associativity statements remain true and are proved
  here from the definitions.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2112_14272

/-! ### 1. Multi-Indices (`TensorIdx`) -/

/-- A multi-index of shape `d : List ℕ`, represented as a list `α` pointwise strictly below `d`. -/
def TensorIdx (d : List ℕ) : Type :=
  {α : List ℕ // List.Forall₂ (· < ·) α d}

namespace TensorIdx

/-- Two multi-indices of the same shape are equal iff their underlying lists are equal. -/
@[ext]
theorem ext {d : List ℕ} {α β : TensorIdx d} (h : α.1 = β.1) : α = β :=
  Subtype.ext h

/-- A multi-index of shape `d` has length `d.length`. -/
theorem length_val {d : List ℕ} (α : TensorIdx d) : α.1.length = d.length :=
  α.2.length_eq

/-- Equivalence between `TensorIdx []` and `Unit`. -/
def nilEquiv : TensorIdx [] ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], .nil⟩
  left_inv α := by
    cases h : α.1 with
    | nil => exact Subtype.ext h.symm
    | cons _ _ => exact absurd (h ▸ α.2) (by simp)
  right_inv _ := rfl

/-- Equivalence splitting the leading dimension of `TensorIdx (n :: d)`. -/
def consEquiv (n : ℕ) (d : List ℕ) : TensorIdx (n :: d) ≃ Fin n × TensorIdx d where
  toFun
    | ⟨[], h⟩ => absurd h (by simp)
    | ⟨a :: α', h⟩ => (⟨a, (List.forall₂_cons.mp h).1⟩, ⟨α', (List.forall₂_cons.mp h).2⟩)
  invFun p := ⟨p.1.1 :: p.2.1, List.Forall₂.cons p.1.2 p.2.2⟩
  left_inv α := by
    rcases α with ⟨_ | ⟨a, α'⟩, h⟩
    · exact absurd h (by simp)
    · rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

/-- Decidable equality on multi-indices inherited from `List ℕ`. -/
instance (d : List ℕ) : DecidableEq (TensorIdx d) :=
  inferInstanceAs (DecidableEq {α : List ℕ // List.Forall₂ (· < ·) α d})

/-- Constructive `Fintype` structure on `TensorIdx d` by recursion on `d`. -/
@[instance_reducible]
def fintypeAux : (d : List ℕ) → Fintype (TensorIdx d)
  | [] => Fintype.ofEquiv Unit nilEquiv.symm
  | n :: d =>
    let _ := fintypeAux d
    Fintype.ofEquiv (Fin n × TensorIdx d) (consEquiv n d).symm

/-- Finiteness of the multi-index type `TensorIdx d`. -/
instance (d : List ℕ) : Fintype (TensorIdx d) :=
  fintypeAux d

/-- The number of multi-indices of shape `d` is the product `d.prod`. -/
theorem card_eq_prod (d : List ℕ) : Fintype.card (TensorIdx d) = d.prod := by
  induction d with
  | nil => rw [List.prod_nil]; exact Fintype.card_congr nilEquiv
  | cons n d ih =>
    rw [List.prod_cons, Fintype.card_congr (consEquiv n d), Fintype.card_prod,
      Fintype.card_fin, ih]

/-- Rank-0 multi-indices form a unique singleton type. -/
instance : Unique (TensorIdx []) where
  default := ⟨[], .nil⟩
  uniq α := nilEquiv.injective (Subsingleton.elim (nilEquiv α) (nilEquiv ⟨[], .nil⟩))

@[simp]
theorem default_val : (default : TensorIdx []).1 = [] := rfl

/-- Transport a multi-index along a shape equality `d₁ = d₂`. -/
def cast {d₁ d₂ : List ℕ} (h : d₁ = d₂) : TensorIdx d₁ ≃ TensorIdx d₂ where
  toFun α := ⟨α.1, h ▸ α.2⟩
  invFun β := ⟨β.1, h.symm ▸ β.2⟩
  left_inv _ := by subst h; rfl
  right_inv _ := by subst h; rfl

@[simp] theorem cast_val {d₁ d₂ : List ℕ} (h : d₁ = d₂) (α : TensorIdx d₁) :
    (cast h α).1 = α.1 := by subst h; rfl
@[simp] theorem cast_rfl {d : List ℕ} (α : TensorIdx d) : cast rfl α = α := rfl
@[simp] theorem cast_symm {d₁ d₂ : List ℕ} (h : d₁ = d₂) : (cast h).symm = cast h.symm := rfl
@[simp] theorem cast_cast {d₁ d₂ d₃ : List ℕ} (h₁ : d₁ = d₂) (h₂ : d₂ = d₃) (α : TensorIdx d₁) :
    cast h₂ (cast h₁ α) = cast (h₁.trans h₂) α := by subst h₁ h₂; rfl

/-- Concatenation equivalence `TensorIdx d₁ × TensorIdx d₂ ≃ TensorIdx (d₁ ++ d₂)`. -/
def appendEquiv (d₁ d₂ : List ℕ) : TensorIdx d₁ × TensorIdx d₂ ≃ TensorIdx (d₁ ++ d₂) where
  toFun p := ⟨p.1.1 ++ p.2.1, List.rel_append p.1.2 p.2.2⟩
  invFun γ :=
    (⟨γ.1.take d₁.length, List.forall₂_take_append γ.1 d₁ d₂ γ.2⟩,
      ⟨γ.1.drop d₁.length, List.forall₂_drop_append γ.1 d₁ d₂ γ.2⟩)
  left_inv p := by
    rcases p with ⟨α, β⟩
    exact Prod.ext (ext (List.take_left' α.2.length_eq)) (ext (List.drop_left' α.2.length_eq))
  right_inv γ := ext (List.take_append_drop d₁.length γ.1)

@[simp] theorem appendEquiv_apply_val (d₁ d₂ : List ℕ) (α : TensorIdx d₁) (β : TensorIdx d₂) :
    (appendEquiv d₁ d₂ (α, β)).1 = α.1 ++ β.1 := rfl
@[simp] theorem appendEquiv_symm_fst_val (d₁ d₂ : List ℕ) (γ : TensorIdx (d₁ ++ d₂)) :
    ((appendEquiv d₁ d₂).symm γ).1.1 = γ.1.take d₁.length := rfl
@[simp] theorem appendEquiv_symm_snd_val (d₁ d₂ : List ℕ) (γ : TensorIdx (d₁ ++ d₂)) :
    ((appendEquiv d₁ d₂).symm γ).2.1 = γ.1.drop d₁.length := rfl

/-- Associativity compatibility of `appendEquiv` with `List.append_assoc`. -/
theorem appendEquiv_assoc (d₁ d₂ d₃ : List ℕ) (α : TensorIdx d₁) (β : TensorIdx d₂)
    (γ : TensorIdx d₃) :
    cast (List.append_assoc d₁ d₂ d₃)
      (appendEquiv (d₁ ++ d₂) d₃ (appendEquiv d₁ d₂ (α, β), γ)) =
      appendEquiv d₁ (d₂ ++ d₃) (α, appendEquiv d₂ d₃ (β, γ)) := by
  ext1; simp [List.append_assoc]

/-- Left unit compatibility of `appendEquiv` with `List.nil_append`. -/
theorem appendEquiv_nil_left (d : List ℕ) (α : TensorIdx d) :
    appendEquiv [] d (default, α) = cast (List.nil_append d).symm α := by
  ext1; change (default : TensorIdx []).1 ++ α.1 = α.1; rw [default_val, List.nil_append]

/-- Right unit compatibility of `appendEquiv` with `List.append_nil`. -/
theorem appendEquiv_nil_right (d : List ℕ) (α : TensorIdx d) :
    appendEquiv d [] (α, default) = cast (List.append_nil d).symm α := by
  ext1; change α.1 ++ (default : TensorIdx []).1 = α.1; rw [default_val, List.append_nil]

/-- Rank-1 multi-index equivalence `TensorIdx [n] ≃ Fin n`. -/
def finEquiv (n : ℕ) : TensorIdx [n] ≃ Fin n :=
  (consEquiv n []).trans (Equiv.prodUnique (Fin n) (TensorIdx []))

@[simp] theorem finEquiv_apply_val (n a : ℕ) (h : List.Forall₂ (· < ·) [a] [n]) :
    ((finEquiv n ⟨[a], h⟩ : Fin n) : ℕ) = a := rfl
@[simp] theorem finEquiv_symm_val (n : ℕ) (i : Fin n) : ((finEquiv n).symm i).1 = [i.1] := rfl

/-- Rank-2 multi-index equivalence `TensorIdx [m, n] ≃ Fin m × Fin n`. -/
def prodFinEquiv (m n : ℕ) : TensorIdx [m, n] ≃ Fin m × Fin n :=
  (consEquiv m [n]).trans (Equiv.prodCongr (Equiv.refl (Fin m)) (finEquiv n))

@[simp] theorem prodFinEquiv_apply_fst (m n a b : ℕ)
    (h : List.Forall₂ (· < ·) [a, b] [m, n]) :
    ((prodFinEquiv m n ⟨[a, b], h⟩).1 : ℕ) = a := rfl
@[simp] theorem prodFinEquiv_apply_snd (m n a b : ℕ)
    (h : List.Forall₂ (· < ·) [a, b] [m, n]) :
    ((prodFinEquiv m n ⟨[a, b], h⟩).2 : ℕ) = b := rfl
@[simp] theorem prodFinEquiv_symm_val (m n : ℕ) (i : Fin m) (j : Fin n) :
    ((prodFinEquiv m n).symm (i, j)).1 = [i.1, j.1] := rfl

/-- `TensorIdx d` is nonempty if and only if every dimension entry of `d` is positive. -/
theorem nonempty_iff_forall_pos {d : List ℕ} :
    Nonempty (TensorIdx d) ↔ ∀ x ∈ d, 0 < x := by
  induction d with
  | nil => simpa using ⟨default⟩
  | cons n d ih =>
    constructor
    · rintro ⟨α⟩ x hx
      obtain ⟨i, β⟩ := consEquiv n d α
      rcases List.mem_cons.mp hx with rfl | hxd
      · exact Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
      · exact (ih.mp ⟨β⟩) x hxd
    · intro hpos
      obtain ⟨β⟩ := ih.mpr fun x hx ↦ hpos x (List.mem_cons_of_mem n hx)
      exact ⟨(consEquiv n d).symm (⟨0, hpos n List.mem_cons_self⟩, β)⟩

end TensorIdx

/-! ### 2. Rank-`m` Complex Tensor Space (`TensorSpace`) -/

/-- The rank-`m` complex tensor space `ℂ^{d₁ × ... × d_m}` equipped with the Frobenius inner
product `⟪T, S⟫_ℂ` and Frobenius norm `‖T‖`. -/
abbrev TensorSpace (d : List ℕ) : Type :=
  EuclideanSpace ℂ (TensorIdx d)

namespace TensorSpace

/-- Isometric linear equivalence transporting tensors along a shape equality `d₁ = d₂`. -/
def cast {d₁ d₂ : List ℕ} (h : d₁ = d₂) : TensorSpace d₁ ≃ₗᵢ[ℂ] TensorSpace d₂ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (TensorIdx.cast h)

@[simp] theorem cast_apply {d₁ d₂ : List ℕ} (h : d₁ = d₂) (T : TensorSpace d₁)
    (α : TensorIdx d₂) : cast h T α = T (TensorIdx.cast h.symm α) := by subst h; rfl
@[simp] theorem cast_symm {d₁ d₂ : List ℕ} (h : d₁ = d₂) : (cast h).symm = cast h.symm := by
  ext T α; subst h; rfl
@[simp] theorem cast_rfl {d : List ℕ} (T : TensorSpace d) : cast rfl T = T := by ext α; simp
@[simp] theorem cast_cast {d₁ d₂ d₃ : List ℕ} (h₁ : d₁ = d₂) (h₂ : d₂ = d₃)
    (T : TensorSpace d₁) : cast h₂ (cast h₁ T) = cast (h₁.trans h₂) T := by subst h₁ h₂; rfl

/-- Tensor product `T₁ ⊗ T₂` of complex tensors of shapes `d₁` and `d₂`. -/
def tensorProd {d₁ d₂ : List ℕ} (T₁ : TensorSpace d₁) (T₂ : TensorSpace d₂) :
    TensorSpace (d₁ ++ d₂) :=
  WithLp.toLp 2 fun γ ↦
    let p := (TensorIdx.appendEquiv d₁ d₂).symm γ
    T₁ p.1 * T₂ p.2

/-- Explicit formula defining `TensorSpace.tensorProd`. -/
theorem tensorProd_def {d₁ d₂ : List ℕ} (T₁ : TensorSpace d₁) (T₂ : TensorSpace d₂) :
    tensorProd T₁ T₂ = WithLp.toLp 2 fun γ ↦
      let p := (TensorIdx.appendEquiv d₁ d₂).symm γ
      T₁ p.1 * T₂ p.2 := rfl

@[simp] theorem tensorProd_apply {d₁ d₂ : List ℕ} (T₁ : TensorSpace d₁) (T₂ : TensorSpace d₂)
    (γ : TensorIdx (d₁ ++ d₂)) :
    tensorProd T₁ T₂ γ =
      T₁ ((TensorIdx.appendEquiv d₁ d₂).symm γ).1 *
        T₂ ((TensorIdx.appendEquiv d₁ d₂).symm γ).2 := rfl

theorem tensorProd_apply_appendEquiv {d₁ d₂ : List ℕ} (T₁ : TensorSpace d₁) (T₂ : TensorSpace d₂)
    (α : TensorIdx d₁) (β : TensorIdx d₂) :
    tensorProd T₁ T₂ (TensorIdx.appendEquiv d₁ d₂ (α, β)) = T₁ α * T₂ β := by simp

/-- Left additivity of `tensorProd`. -/
theorem tensorProd_add_left {d₁ d₂ : List ℕ} (T₁ T₁' : TensorSpace d₁) (T₂ : TensorSpace d₂) :
    tensorProd (T₁ + T₁') T₂ = tensorProd T₁ T₂ + tensorProd T₁' T₂ := by ext γ; simp [add_mul]

/-- Right additivity of `tensorProd`. -/
theorem tensorProd_add_right {d₁ d₂ : List ℕ} (T₁ : TensorSpace d₁) (T₂ T₂' : TensorSpace d₂) :
    tensorProd T₁ (T₂ + T₂') = tensorProd T₁ T₂ + tensorProd T₁ T₂' := by ext γ; simp [mul_add]

/-- Left `ℂ`-homogeneity of `tensorProd`. -/
theorem tensorProd_smul_left {d₁ d₂ : List ℕ} (c : ℂ) (T₁ : TensorSpace d₁)
    (T₂ : TensorSpace d₂) :
    tensorProd (c • T₁) T₂ = c • tensorProd T₁ T₂ := by ext γ; simp [mul_assoc]

/-- Right `ℂ`-homogeneity of `tensorProd`. -/
theorem tensorProd_smul_right {d₁ d₂ : List ℕ} (c : ℂ) (T₁ : TensorSpace d₁)
    (T₂ : TensorSpace d₂) :
    tensorProd T₁ (c • T₂) = c • tensorProd T₁ T₂ := by ext γ; simp [mul_left_comm]

/-- Left zero annihilation for `tensorProd`. -/
theorem tensorProd_zero_left {d₁ d₂ : List ℕ} (T₂ : TensorSpace d₂) :
    tensorProd (0 : TensorSpace d₁) T₂ = 0 := by ext γ; simp

/-- Right zero annihilation for `tensorProd`. -/
theorem tensorProd_zero_right {d₁ d₂ : List ℕ} (T₁ : TensorSpace d₁) :
    tensorProd T₁ (0 : TensorSpace d₂) = 0 := by ext γ; simp

/-- Multiplicativity of the Frobenius inner product under tensor products:
`⟪T₁ ⊗ T₂, S₁ ⊗ S₂⟫ = ⟪T₁, S₁⟫ * ⟪T₂, S₂⟫`. -/
theorem inner_tensorProd {d₁ d₂ : List ℕ} (T₁ S₁ : TensorSpace d₁) (T₂ S₂ : TensorSpace d₂) :
    ⟪tensorProd T₁ T₂, tensorProd S₁ S₂⟫_ℂ = ⟪T₁, S₁⟫_ℂ * ⟪T₂, S₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', tensorProd_apply]
  have hsum :
      ∑ i : TensorIdx (d₁ ++ d₂),
          starRingEnd ℂ (T₁ ((TensorIdx.appendEquiv d₁ d₂).symm i).1 *
            T₂ ((TensorIdx.appendEquiv d₁ d₂).symm i).2) *
            (S₁ ((TensorIdx.appendEquiv d₁ d₂).symm i).1 *
            S₂ ((TensorIdx.appendEquiv d₁ d₂).symm i).2) =
        ∑ p : TensorIdx d₁ × TensorIdx d₂,
          starRingEnd ℂ (T₁ p.1 * T₂ p.2) * (S₁ p.1 * S₂ p.2) :=
    Fintype.sum_equiv (TensorIdx.appendEquiv d₁ d₂).symm _ _ fun _ ↦ rfl
  rw [hsum, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_mul]; ring

/-- Multiplicativity of the Frobenius norm under tensor products:
`‖T₁ ⊗ T₂‖ = ‖T₁‖ * ‖T₂‖`. -/
theorem norm_tensorProd {d₁ d₂ : List ℕ} (T₁ : TensorSpace d₁) (T₂ : TensorSpace d₂) :
    ‖tensorProd T₁ T₂‖ = ‖T₁‖ * ‖T₂‖ := by
  have hnorm : ∀ {d' : List ℕ} (X : TensorSpace d'), ((‖X‖ ^ 2 : ℝ) : ℂ) = ⟪X, X⟫_ℂ := fun X ↦ by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, hnorm, hnorm, hnorm, inner_tensorProd]

/-- Associativity of the tensor product up to canonical shape transport. -/
theorem tensorProd_assoc {d₁ d₂ d₃ : List ℕ}
    (T₁ : TensorSpace d₁) (T₂ : TensorSpace d₂) (T₃ : TensorSpace d₃) :
    cast (List.append_assoc d₁ d₂ d₃) (tensorProd (tensorProd T₁ T₂) T₃) =
      tensorProd T₁ (tensorProd T₂ T₃) := by
  ext γ
  obtain ⟨⟨α, q⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ (d₂ ++ d₃)).surjective γ
  obtain ⟨⟨β, δ⟩, rfl⟩ := (TensorIdx.appendEquiv d₂ d₃).surjective q
  have hcast : TensorIdx.cast (List.append_assoc d₁ d₂ d₃).symm
      (TensorIdx.appendEquiv d₁ (d₂ ++ d₃) (α, TensorIdx.appendEquiv d₂ d₃ (β, δ))) =
      TensorIdx.appendEquiv (d₁ ++ d₂) d₃ (TensorIdx.appendEquiv d₁ d₂ (α, β), δ) := by
    rw [← TensorIdx.appendEquiv_assoc]; simp
  rw [cast_apply, hcast, tensorProd_apply_appendEquiv, tensorProd_apply_appendEquiv,
    tensorProd_apply_appendEquiv, tensorProd_apply_appendEquiv]
  ring

/-- The unit rank-0 tensor `1 ∈ ℂ^{∅}`. -/
def tensorOne : TensorSpace [] :=
  WithLp.toLp 2 fun _ ↦ (1 : ℂ)

@[simp] theorem tensorOne_apply (α : TensorIdx []) : tensorOne α = 1 := rfl
@[simp] theorem norm_tensorOne : ‖tensorOne‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp

/-- Left identity law for `tensorOne` under `tensorProd`. -/
theorem tensorProd_one_left {d : List ℕ} (T : TensorSpace d) :
    cast (List.nil_append d) (tensorProd tensorOne T) = T := by
  ext α
  rw [cast_apply, ← TensorIdx.appendEquiv_nil_left, tensorProd_apply_appendEquiv,
    tensorOne_apply, one_mul]

/-- Right identity law for `tensorOne` under `tensorProd`. -/
theorem tensorProd_one_right {d : List ℕ} (T : TensorSpace d) :
    cast (List.append_nil d) (tensorProd T tensorOne) = T := by
  ext α
  rw [cast_apply, ← TensorIdx.appendEquiv_nil_right, tensorProd_apply_appendEquiv,
    tensorOne_apply, mul_one]

/-- Entrywise complex conjugation of a tensor. -/
def conj {d : List ℕ} (T : TensorSpace d) : TensorSpace d :=
  WithLp.toLp 2 fun α ↦ star (T α)

/-- Explicit formula defining `TensorSpace.conj`. -/
theorem conj_def {d : List ℕ} (T : TensorSpace d) :
    T.conj = WithLp.toLp 2 fun α ↦ star (T α) := rfl

@[simp] theorem conj_apply {d : List ℕ} (T : TensorSpace d) (α : TensorIdx d) :
    T.conj α = star (T α) := rfl
@[simp] theorem conj_conj {d : List ℕ} (T : TensorSpace d) : T.conj.conj = T := by ext α; simp
@[simp] theorem conj_add {d : List ℕ} (T S : TensorSpace d) :
    (T + S).conj = T.conj + S.conj := by ext α; simp
@[simp] theorem conj_smul {d : List ℕ} (c : ℂ) (T : TensorSpace d) :
    (c • T).conj = star c • T.conj := by ext α; simp
@[simp] theorem conj_tensorProd {d₁ d₂ : List ℕ} (T₁ : TensorSpace d₁) (T₂ : TensorSpace d₂) :
    (tensorProd T₁ T₂).conj = tensorProd T₁.conj T₂.conj := by ext γ; simp
@[simp] theorem conj_tensorOne : tensorOne.conj = tensorOne := by ext α; simp
@[simp] theorem norm_conj {d : List ℕ} (T : TensorSpace d) : ‖T.conj‖ = ‖T‖ := by
  simp [EuclideanSpace.norm_eq]

/-- A complex tensor is real when all its entries have zero imaginary part. -/
def IsRealTensor {d : List ℕ} (T : TensorSpace d) : Prop :=
  ∀ α, (T α).im = 0

/-- Definitional unfolding of `IsRealTensor`. -/
theorem isRealTensor_def {d : List ℕ} (T : TensorSpace d) :
    IsRealTensor T ↔ ∀ α, (T α).im = 0 := Iff.rfl

/-- Every entry of a real tensor has zero imaginary part. -/
theorem IsRealTensor.im_eq_zero {d : List ℕ} {T : TensorSpace d} (hT : IsRealTensor T)
    (α : TensorIdx d) : (T α).im = 0 := hT α

/-- A tensor is real iff it equals its entrywise complex conjugate. -/
theorem isRealTensor_iff_conj_eq {d : List ℕ} (T : TensorSpace d) :
    IsRealTensor T ↔ T.conj = T := by
  constructor
  · intro hT; ext α; exact Complex.ext (by simp) (by simp [hT.im_eq_zero α])
  · intro hT α
    have h := congrArg (fun S : TensorSpace d ↦ (S α).im) hT
    simp only [conj_apply, Complex.star_def, Complex.conj_im] at h
    linarith

/-- The zero tensor is real. -/
theorem isRealTensor_zero {d : List ℕ} : IsRealTensor (0 : TensorSpace d) := fun _ ↦ rfl

/-- Sum of real tensors is real. -/
theorem IsRealTensor.add {d : List ℕ} {T S : TensorSpace d}
    (hT : IsRealTensor T) (hS : IsRealTensor S) : IsRealTensor (T + S) :=
  fun α ↦ by simp [hT.im_eq_zero α, hS.im_eq_zero α]

/-- Negation of a real tensor is real. -/
theorem IsRealTensor.neg {d : List ℕ} {T : TensorSpace d} (hT : IsRealTensor T) :
    IsRealTensor (-T) := fun α ↦ by simp [hT.im_eq_zero α]

/-- Difference of real tensors is real. -/
theorem IsRealTensor.sub {d : List ℕ} {T S : TensorSpace d}
    (hT : IsRealTensor T) (hS : IsRealTensor S) : IsRealTensor (T - S) :=
  fun α ↦ by simp [hT.im_eq_zero α, hS.im_eq_zero α]

/-- Real scalar multiple of a real tensor is real. -/
theorem IsRealTensor.smul_real {d : List ℕ} (r : ℝ) {T : TensorSpace d}
    (hT : IsRealTensor T) : IsRealTensor (r • T) :=
  fun α ↦ by simp [Complex.real_smul, hT.im_eq_zero α]

/-- Tensor product of real tensors is real. -/
theorem IsRealTensor.tensorProd {d₁ d₂ : List ℕ} {T₁ : TensorSpace d₁} {T₂ : TensorSpace d₂}
    (h₁ : IsRealTensor T₁) (h₂ : IsRealTensor T₂) : IsRealTensor (tensorProd T₁ T₂) :=
  fun γ ↦ by simp [Complex.mul_im, h₁.im_eq_zero, h₂.im_eq_zero]

/-- The unit rank-0 tensor `tensorOne` is real. -/
theorem isRealTensor_tensorOne : IsRealTensor tensorOne := fun _ ↦ rfl

/-- Shape transport preserves `IsRealTensor`. -/
theorem IsRealTensor.cast {d₁ d₂ : List ℕ} (h : d₁ = d₂) {T : TensorSpace d₁}
    (hT : IsRealTensor T) : IsRealTensor (cast h T) :=
  fun α ↦ by simp [hT.im_eq_zero]

/-- The Frobenius inner product of two real tensors has zero imaginary part. -/
theorem IsRealTensor.inner_im_eq_zero {d : List ℕ} {T S : TensorSpace d}
    (hT : IsRealTensor T) (hS : IsRealTensor S) : (⟪T, S⟫_ℂ).im = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', Complex.im_sum]
  exact Finset.sum_eq_zero fun α _ ↦ by
    simp [Complex.mul_im, hT.im_eq_zero α, hS.im_eq_zero α]

/-- Canonical linear isometric equivalence `TensorSpace [] ≃ₗᵢ[ℂ] ℂ`. -/
def rankZeroEquiv : TensorSpace [] ≃ₗᵢ[ℂ] ℂ where
  toFun T := T default
  invFun z := WithLp.toLp 2 fun _ ↦ z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv T := by ext α; rw [Subsingleton.elim α default]
  right_inv _ := rfl
  norm_map' T := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)]; rfl

@[simp] theorem rankZeroEquiv_apply (T : TensorSpace []) : rankZeroEquiv T = T default := rfl
@[simp] theorem rankZeroEquiv_symm_apply (z : ℂ) (α : TensorIdx []) :
    rankZeroEquiv.symm z α = z := rfl
/-- `rankZeroEquiv` sends `tensorOne` to `1 : ℂ`. -/
theorem rankZeroEquiv_tensorOne : rankZeroEquiv tensorOne = 1 := rfl

/-- Canonical linear isometric equivalence `TensorSpace [n] ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)`. -/
def rankOneEquiv (n : ℕ) : TensorSpace [n] ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (TensorIdx.finEquiv n)

@[simp] theorem rankOneEquiv_apply (n : ℕ) (T : TensorSpace [n]) (i : Fin n) :
    rankOneEquiv n T i = T ((TensorIdx.finEquiv n).symm i) := rfl
@[simp] theorem rankOneEquiv_symm_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n))
    (α : TensorIdx [n]) : (rankOneEquiv n).symm v α = v (TensorIdx.finEquiv n α) := by
  rw [rankOneEquiv, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

section RankTwo

open scoped Matrix.Norms.Frobenius

/-- Canonical linear isometric equivalence between rank-2 tensors `TensorSpace [m, n]` and
`m × n` complex matrices equipped with the Frobenius norm. -/
def rankTwoEquiv (m n : ℕ) : TensorSpace [m, n] ≃ₗᵢ[ℂ] Matrix (Fin m) (Fin n) ℂ where
  toFun T := Matrix.of fun i j ↦ T ((TensorIdx.prodFinEquiv m n).symm (i, j))
  invFun M := WithLp.toLp 2 fun α ↦
    M (TensorIdx.prodFinEquiv m n α).1 (TensorIdx.prodFinEquiv m n α).2
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  left_inv T := by ext α; simp
  right_inv M := by ext i j; simp
  norm_map' T := by
    change ‖Matrix.of fun i j ↦ T ((TensorIdx.prodFinEquiv m n).symm (i, j))‖ = ‖T‖
    rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, ← Real.sqrt_eq_rpow]
    congr 1
    simp_rw [Matrix.of_apply, Real.rpow_two]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv (TensorIdx.prodFinEquiv m n).symm _
      (fun α ↦ ‖T α‖ ^ 2) (fun _ ↦ rfl)]

@[simp] theorem rankTwoEquiv_apply (m n : ℕ) (T : TensorSpace [m, n]) (i : Fin m) (j : Fin n) :
    rankTwoEquiv m n T i j = T ((TensorIdx.prodFinEquiv m n).symm (i, j)) := rfl
@[simp] theorem rankTwoEquiv_symm_apply (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℂ)
    (α : TensorIdx [m, n]) :
    (rankTwoEquiv m n).symm M α =
      M (TensorIdx.prodFinEquiv m n α).1 (TensorIdx.prodFinEquiv m n α).2 := rfl

end RankTwo

end TensorSpace

/-! ### 3. Block Skew-Hermitian Natural Frequency Tensors (`NatFreqTensor`) -/

/-- Block skew-Hermitian rank-`2m` natural frequency tensor of shape `d × d`, represented as a
skew-Hermitian matrix indexed by `TensorIdx d` (Definition 3.1(2)). -/
@[ext]
structure NatFreqTensor (d : List ℕ) where
  /-- Underlying `TensorIdx d × TensorIdx d` complex matrix. -/
  toMatrix : Matrix (TensorIdx d) (TensorIdx d) ℂ
  /-- Block skew-Hermitian condition `[A]_{α₀, α₁} = -[Ā]_{α₁, α₀}`. -/
  skewHermitian : toMatrixᴴ = -toMatrix

namespace NatFreqTensor

/-- Entrywise block skew-Hermitian identity `star (A_{β, α}) = -A_{α, β}`. -/
theorem skewHermitian_apply {d : List ℕ} (A : NatFreqTensor d) (α β : TensorIdx d) :
    star (A.toMatrix β α) = -A.toMatrix α β :=
  congr_fun (congr_fun A.skewHermitian α) β

/-- Entrywise form `A_{α, β} = -star (A_{β, α})`. -/
theorem toMatrix_apply_eq_neg_conj {d : List ℕ} (A : NatFreqTensor d) (α β : TensorIdx d) :
    A.toMatrix α β = -star (A.toMatrix β α) := by
  have h := A.skewHermitian_apply α β
  rw [← neg_eq_iff_eq_neg] at h
  exact h.symm

/-- Zero natural frequency tensor. -/
instance (d : List ℕ) : Zero (NatFreqTensor d) where
  zero := ⟨0, by simp⟩

/-- Sum of two skew-Hermitian natural frequency tensors. -/
instance (d : List ℕ) : Add (NatFreqTensor d) where
  add A B := ⟨A.toMatrix + B.toMatrix, by
    rw [Matrix.conjTranspose_add, A.skewHermitian, B.skewHermitian, neg_add]⟩

/-- Negation of a skew-Hermitian natural frequency tensor. -/
instance (d : List ℕ) : Neg (NatFreqTensor d) where
  neg A := ⟨-A.toMatrix, by rw [Matrix.conjTranspose_neg, A.skewHermitian]⟩

/-- Difference of two skew-Hermitian natural frequency tensors. -/
instance (d : List ℕ) : Sub (NatFreqTensor d) where
  sub A B := ⟨A.toMatrix - B.toMatrix, by
    rw [Matrix.conjTranspose_sub, A.skewHermitian, B.skewHermitian]; abel⟩

/-- Additive commutative group structure on `NatFreqTensor d`. -/
instance (d : List ℕ) : AddCommGroup (NatFreqTensor d) where
  zero := 0
  add := (· + ·)
  neg := (-·)
  sub := (· - ·)
  add_assoc A B C := by ext α β; exact add_assoc _ _ _
  zero_add A := by ext α β; exact zero_add _
  add_zero A := by ext α β; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel A := by ext α β; exact neg_add_cancel _
  add_comm A B := by ext α β; exact add_comm _ _
  sub_eq_add_neg A B := by ext α β; exact sub_eq_add_neg _ _

@[simp] theorem toMatrix_zero (d : List ℕ) : (0 : NatFreqTensor d).toMatrix = 0 := rfl
@[simp] theorem toMatrix_add {d : List ℕ} (A B : NatFreqTensor d) :
    (A + B).toMatrix = A.toMatrix + B.toMatrix := rfl
@[simp] theorem toMatrix_neg {d : List ℕ} (A : NatFreqTensor d) :
    (-A).toMatrix = -A.toMatrix := rfl
@[simp] theorem toMatrix_sub {d : List ℕ} (A B : NatFreqTensor d) :
    (A - B).toMatrix = A.toMatrix - B.toMatrix := rfl

/-- Real scalar multiplication on skew-Hermitian natural frequency tensors. -/
instance (d : List ℕ) : SMul ℝ (NatFreqTensor d) where
  smul r A := ⟨(r : ℂ) • A.toMatrix, by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, A.skewHermitian,
      smul_neg]⟩

@[simp] theorem toMatrix_smul {d : List ℕ} (r : ℝ) (A : NatFreqTensor d) :
    (r • A).toMatrix = (r : ℂ) • A.toMatrix := rfl

/-- Real vector space structure on `NatFreqTensor d`. -/
instance (d : List ℕ) : Module ℝ (NatFreqTensor d) where
  one_smul A := by ext α β; simp
  mul_smul r s A := by ext α β; simp [mul_assoc]
  smul_zero r := by ext α β; simp
  smul_add r A B := by ext α β; simp [mul_add]
  add_smul r s A := by ext α β; simp [add_mul]
  zero_smul A := by ext α β; simp

/-- A natural frequency tensor is real when all its entries have zero imaginary part (hence it is
real skew-symmetric). -/
def IsRealFreq {d : List ℕ} (A : NatFreqTensor d) : Prop :=
  ∀ α β, (A.toMatrix α β).im = 0

/-- Definitional unfolding of `IsRealFreq`. -/
theorem isRealFreq_def {d : List ℕ} (A : NatFreqTensor d) :
    IsRealFreq A ↔ ∀ α β, (A.toMatrix α β).im = 0 := Iff.rfl

/-- Every entry of a real natural frequency tensor has zero imaginary part. -/
theorem IsRealFreq.im_eq_zero {d : List ℕ} {A : NatFreqTensor d} (hA : IsRealFreq A)
    (α β : TensorIdx d) : (A.toMatrix α β).im = 0 := hA α β

/-- A skew-Hermitian natural frequency tensor has real entries iff it is skew-symmetric. -/
theorem isRealFreq_iff_transpose_eq_neg {d : List ℕ} (A : NatFreqTensor d) :
    IsRealFreq A ↔ A.toMatrixᵀ = -A.toMatrix := by
  constructor
  · intro hA; ext α β
    have hconj : star (A.toMatrix β α) = A.toMatrix β α :=
      Complex.ext (by simp) (by simp [hA.im_eq_zero β α])
    simpa [hconj] using A.skewHermitian_apply α β
  · intro hT α β
    have h1 : A.toMatrix β α = -A.toMatrix α β := congr_fun (congr_fun hT α) β
    have hconj : star (A.toMatrix β α) = A.toMatrix β α := (A.skewHermitian_apply α β).trans h1.symm
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    have : (A.toMatrix β α).im = 0 := by linarith
    have hsym := congrArg Complex.im h1
    simp only [Complex.neg_im, this] at hsym
    linarith

/-- The zero natural frequency tensor is real. -/
theorem isRealFreq_zero (d : List ℕ) : IsRealFreq (0 : NatFreqTensor d) := fun _ _ ↦ rfl

/-- Sum of real natural frequency tensors is real. -/
theorem IsRealFreq.add {d : List ℕ} {A B : NatFreqTensor d}
    (hA : IsRealFreq A) (hB : IsRealFreq B) : IsRealFreq (A + B) :=
  fun α β ↦ by simp [hA.im_eq_zero α β, hB.im_eq_zero α β]

/-- Negation of a real natural frequency tensor is real. -/
theorem IsRealFreq.neg {d : List ℕ} {A : NatFreqTensor d} (hA : IsRealFreq A) :
    IsRealFreq (-A) := fun α β ↦ by simp [hA.im_eq_zero α β]

/-- Difference of real natural frequency tensors is real. -/
theorem IsRealFreq.sub {d : List ℕ} {A B : NatFreqTensor d}
    (hA : IsRealFreq A) (hB : IsRealFreq B) : IsRealFreq (A - B) :=
  fun α β ↦ by simp [hA.im_eq_zero α β, hB.im_eq_zero α β]

/-- Real scalar multiple of a real natural frequency tensor is real. -/
theorem IsRealFreq.smul {d : List ℕ} (r : ℝ) {A : NatFreqTensor d} (hA : IsRealFreq A) :
    IsRealFreq (r • A) := fun α β ↦ by simp [hA.im_eq_zero α β]

/-- Contraction action `A T` of a rank-`2m` natural frequency tensor `A` on a rank-`m` tensor `T`:
`[A T]_α = ∑_β [A]_{α, β} [T]_β`. -/
def apply {d : List ℕ} (A : NatFreqTensor d) (T : TensorSpace d) : TensorSpace d :=
  WithLp.toLp 2 (A.toMatrix *ᵥ T.ofLp)

/-- Explicit formula defining `NatFreqTensor.apply`. -/
theorem apply_def {d : List ℕ} (A : NatFreqTensor d) (T : TensorSpace d) :
    A.apply T = WithLp.toLp 2 (A.toMatrix *ᵥ T.ofLp) := rfl

@[simp] theorem apply_apply {d : List ℕ} (A : NatFreqTensor d) (T : TensorSpace d)
    (α : TensorIdx d) : A.apply T α = ∑ β, A.toMatrix α β * T β := rfl
@[simp] theorem zero_apply {d : List ℕ} (T : TensorSpace d) :
    (0 : NatFreqTensor d).apply T = 0 := by ext α; simp

/-- Additivity of `NatFreqTensor.apply` in the tensor argument. -/
theorem apply_add {d : List ℕ} (A : NatFreqTensor d) (T S : TensorSpace d) :
    A.apply (T + S) = A.apply T + A.apply S := by ext α; simp [mul_add, Finset.sum_add_distrib]

/-- `ℂ`-homogeneity of `NatFreqTensor.apply` in the tensor argument. -/
theorem apply_smul {d : List ℕ} (A : NatFreqTensor d) (c : ℂ) (T : TensorSpace d) :
    A.apply (c • T) = c • A.apply T := by ext α; simp [Finset.mul_sum, mul_left_comm]

/-- Action of `NatFreqTensor.apply` on zero. -/
theorem apply_zero {d : List ℕ} (A : NatFreqTensor d) : A.apply 0 = 0 := by ext α; simp

/-- Additivity of `NatFreqTensor.apply` in the frequency tensor. -/
theorem add_apply {d : List ℕ} (A B : NatFreqTensor d) (T : TensorSpace d) :
    (A + B).apply T = A.apply T + B.apply T := by ext α; simp [add_mul, Finset.sum_add_distrib]

/-- `ℝ`-homogeneity of `NatFreqTensor.apply` in the frequency tensor. -/
theorem smul_apply {d : List ℕ} (r : ℝ) (A : NatFreqTensor d) (T : TensorSpace d) :
    (r • A).apply T = (r : ℂ) • A.apply T := by ext α; simp [Finset.mul_sum, mul_assoc]

/-- The bounded `ℂ`-linear operator on `TensorSpace d` induced by a natural frequency tensor. -/
def toContinuousLinearMap {d : List ℕ} (A : NatFreqTensor d) :
    TensorSpace d →L[ℂ] TensorSpace d :=
  (Matrix.toEuclideanLin A.toMatrix).toContinuousLinearMap

@[simp] theorem toContinuousLinearMap_apply {d : List ℕ} (A : NatFreqTensor d)
    (T : TensorSpace d) : A.toContinuousLinearMap T = A.apply T := rfl

/-- Skew-Hermiticity implies `Re ⟪T, A.apply T⟫ = 0`, preserving Frobenius norms along the free
flow. -/
theorem re_inner_apply_self_eq_zero {d : List ℕ} (A : NatFreqTensor d) (T : TensorSpace d) :
    (⟪T, A.apply T⟫_ℂ).re = 0 := by
  have hconj : star ⟪T, A.apply T⟫_ℂ = -⟪T, A.apply T⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', apply_apply, Finset.mul_sum,
      Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hsk : (starRingEnd ℂ) (A.toMatrix β α) = -A.toMatrix α β := A.skewHermitian_apply α β
    rw [hsk]; ring
  have hre := congrArg Complex.re hconj
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

/-- Applying a real frequency tensor to a real tensor yields a real tensor. -/
theorem IsRealFreq.apply {d : List ℕ} {A : NatFreqTensor d} {T : TensorSpace d}
    (hA : IsRealFreq A) (hT : TensorSpace.IsRealTensor T) :
    TensorSpace.IsRealTensor (A.apply T) := by
  intro α
  simp only [apply_apply, Complex.im_sum]
  exact Finset.sum_eq_zero fun β _ ↦ by simp [Complex.mul_im, hA.im_eq_zero α β, hT.im_eq_zero β]

/-- Additive equivalence transporting natural frequency tensors along a shape equality `d₁ = d₂`. -/
def cast {d₁ d₂ : List ℕ} (h : d₁ = d₂) : NatFreqTensor d₁ ≃+ NatFreqTensor d₂ where
  toFun A :=
    { toMatrix := Matrix.of fun α β ↦ A.toMatrix (TensorIdx.cast h.symm α) (TensorIdx.cast h.symm β)
      skewHermitian := by
        ext α β
        simpa [Matrix.conjTranspose_apply] using
          A.skewHermitian_apply (TensorIdx.cast h.symm α) (TensorIdx.cast h.symm β) }
  invFun B :=
    { toMatrix := Matrix.of fun α β ↦ B.toMatrix (TensorIdx.cast h α) (TensorIdx.cast h β)
      skewHermitian := by
        ext α β
        simpa [Matrix.conjTranspose_apply] using
          B.skewHermitian_apply (TensorIdx.cast h α) (TensorIdx.cast h β) }
  left_inv A := by subst h; ext α β; simp
  right_inv B := by subst h; ext α β; simp
  map_add' A₁ A₂ := by ext α β; rfl

@[simp] theorem cast_toMatrix {d₁ d₂ : List ℕ} (h : d₁ = d₂) (A : NatFreqTensor d₁)
    (α β : TensorIdx d₂) :
    (cast h A).toMatrix α β = A.toMatrix (TensorIdx.cast h.symm α) (TensorIdx.cast h.symm β) := rfl
@[simp] theorem cast_rfl {d : List ℕ} (A : NatFreqTensor d) : cast rfl A = A := by ext α β; simp
@[simp] theorem cast_symm {d₁ d₂ : List ℕ} (h : d₁ = d₂) : (cast h).symm = cast h.symm := rfl
@[simp] theorem cast_cast {d₁ d₂ d₃ : List ℕ} (h₁ : d₁ = d₂) (h₂ : d₂ = d₃)
    (A : NatFreqTensor d₁) : cast h₂ (cast h₁ A) = cast (h₁.trans h₂) A := by subst h₁ h₂; rfl

/-- Shape transport intertwines `NatFreqTensor.apply` and `TensorSpace.cast`. -/
theorem cast_apply {d₁ d₂ : List ℕ} (h : d₁ = d₂) (A : NatFreqTensor d₁) (T : TensorSpace d₁) :
    (cast h A).apply (TensorSpace.cast h T) = TensorSpace.cast h (A.apply T) := by subst h; simp

/-- Shape transport preserves `IsRealFreq`. -/
theorem IsRealFreq.cast {d₁ d₂ : List ℕ} (h : d₁ = d₂) {A : NatFreqTensor d₁}
    (hA : IsRealFreq A) : IsRealFreq (cast h A) :=
  fun α β ↦ by simp [hA.im_eq_zero]

/-- Fusion `A₁ ⋆_F A₂` of natural frequency tensors (Definition 4.1(ii)):
`[A₁ ⋆_F A₂]_{β₀ γ₀ β₁ γ₁} = [A₁]_{β₀ β₁} δ_{γ₀ γ₁} + δ_{β₀ β₁} [A₂]_{γ₀ γ₁}`. -/
def fuseFreq {d₁ d₂ : List ℕ} (A₁ : NatFreqTensor d₁) (A₂ : NatFreqTensor d₂) :
    NatFreqTensor (d₁ ++ d₂) where
  toMatrix := Matrix.of fun μ ν ↦
    let p₀ := (TensorIdx.appendEquiv d₁ d₂).symm μ
    let p₁ := (TensorIdx.appendEquiv d₁ d₂).symm ν
    (if p₀.2 = p₁.2 then A₁.toMatrix p₀.1 p₁.1 else 0) +
      (if p₀.1 = p₁.1 then A₂.toMatrix p₀.2 p₁.2 else 0)
  skewHermitian := by
    ext μ ν
    obtain ⟨⟨α₀, β₀⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective μ
    obtain ⟨⟨α₁, β₁⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective ν
    dsimp [Matrix.conjTranspose_apply]
    rw [← Complex.star_def]
    rcases eq_or_ne α₀ α₁ with rfl | hα <;> rcases eq_or_ne β₀ β₁ with rfl | hβ
    · simp [A₁.skewHermitian_apply, A₂.skewHermitian_apply, add_comm]
    · simp [hβ, hβ.symm, A₂.skewHermitian_apply]
    · simp [hα, hα.symm, A₁.skewHermitian_apply]
    · simp [hα, hβ, hα.symm, hβ.symm]

/-- Explicit matrix entry formula defining `fuseFreq`. -/
theorem fuseFreq_def {d₁ d₂ : List ℕ} (A₁ : NatFreqTensor d₁) (A₂ : NatFreqTensor d₂)
    (μ ν : TensorIdx (d₁ ++ d₂)) :
    (fuseFreq A₁ A₂).toMatrix μ ν =
      (if ((TensorIdx.appendEquiv d₁ d₂).symm μ).2 = ((TensorIdx.appendEquiv d₁ d₂).symm ν).2
        then A₁.toMatrix ((TensorIdx.appendEquiv d₁ d₂).symm μ).1
          ((TensorIdx.appendEquiv d₁ d₂).symm ν).1
        else 0) +
      (if ((TensorIdx.appendEquiv d₁ d₂).symm μ).1 = ((TensorIdx.appendEquiv d₁ d₂).symm ν).1
        then A₂.toMatrix ((TensorIdx.appendEquiv d₁ d₂).symm μ).2
          ((TensorIdx.appendEquiv d₁ d₂).symm ν).2
        else 0) := rfl

@[simp] theorem fuseFreq_toMatrix_appendEquiv {d₁ d₂ : List ℕ}
    (A₁ : NatFreqTensor d₁) (A₂ : NatFreqTensor d₂)
    (α₀ α₁ : TensorIdx d₁) (β₀ β₁ : TensorIdx d₂) :
    (fuseFreq A₁ A₂).toMatrix (TensorIdx.appendEquiv d₁ d₂ (α₀, β₀))
      (TensorIdx.appendEquiv d₁ d₂ (α₁, β₁)) =
      (if β₀ = β₁ then A₁.toMatrix α₀ α₁ else 0) +
        (if α₀ = α₁ then A₂.toMatrix β₀ β₁ else 0) := by
  rw [fuseFreq_def]; simp

/-- Action of the fused frequency tensor on a pure tensor product (equation `\eqref{D-10}`):
`(A₁ ⋆_F A₂)(T₁ ⊗ T₂) = (A₁ T₁) ⊗ T₂ + T₁ ⊗ (A₂ T₂)`. -/
theorem fuseFreq_apply_tensorProd {d₁ d₂ : List ℕ}
    (A₁ : NatFreqTensor d₁) (A₂ : NatFreqTensor d₂)
    (T₁ : TensorSpace d₁) (T₂ : TensorSpace d₂) :
    (fuseFreq A₁ A₂).apply (TensorSpace.tensorProd T₁ T₂) =
      TensorSpace.tensorProd (A₁.apply T₁) T₂ + TensorSpace.tensorProd T₁ (A₂.apply T₂) := by
  ext μ
  obtain ⟨⟨α₀, β₀⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective μ
  simp only [apply_apply, PiLp.add_apply, TensorSpace.tensorProd_apply_appendEquiv]
  have hsum :
      ∑ ν : TensorIdx (d₁ ++ d₂),
          (fuseFreq A₁ A₂).toMatrix (TensorIdx.appendEquiv d₁ d₂ (α₀, β₀)) ν *
            (TensorSpace.tensorProd T₁ T₂) ν =
        ∑ p : TensorIdx d₁ × TensorIdx d₂,
          ((if β₀ = p.2 then A₁.toMatrix α₀ p.1 else 0) +
            (if α₀ = p.1 then A₂.toMatrix β₀ p.2 else 0)) * (T₁ p.1 * T₂ p.2) :=
    Fintype.sum_equiv (TensorIdx.appendEquiv d₁ d₂).symm _ _ fun ν ↦ by
      obtain ⟨⟨α₁, β₁⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective ν
      rw [Equiv.symm_apply_apply, fuseFreq_toMatrix_appendEquiv,
        TensorSpace.tensorProd_apply_appendEquiv]
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · simp [ite_mul, Finset.sum_mul, mul_assoc]
  · rw [Finset.sum_comm]; simp [ite_mul, Finset.mul_sum, mul_left_comm]

/-- Associativity of `fuseFreq` (Lemma 5.2). -/
theorem fuseFreq_assoc {d₁ d₂ d₃ : List ℕ}
    (A₁ : NatFreqTensor d₁) (A₂ : NatFreqTensor d₂) (A₃ : NatFreqTensor d₃) :
    cast (List.append_assoc d₁ d₂ d₃) (fuseFreq (fuseFreq A₁ A₂) A₃) =
      fuseFreq A₁ (fuseFreq A₂ A₃) := by
  ext μ ν
  obtain ⟨⟨α₀, q₀⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ (d₂ ++ d₃)).surjective μ
  obtain ⟨⟨β₀, γ₀⟩, rfl⟩ := (TensorIdx.appendEquiv d₂ d₃).surjective q₀
  obtain ⟨⟨α₁, q₁⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ (d₂ ++ d₃)).surjective ν
  obtain ⟨⟨β₁, γ₁⟩, rfl⟩ := (TensorIdx.appendEquiv d₂ d₃).surjective q₁
  have hcast₀ : TensorIdx.cast (List.append_assoc d₁ d₂ d₃).symm
      (TensorIdx.appendEquiv d₁ (d₂ ++ d₃) (α₀, TensorIdx.appendEquiv d₂ d₃ (β₀, γ₀))) =
      TensorIdx.appendEquiv (d₁ ++ d₂) d₃ (TensorIdx.appendEquiv d₁ d₂ (α₀, β₀), γ₀) := by
    rw [← TensorIdx.appendEquiv_assoc]; simp
  have hcast₁ : TensorIdx.cast (List.append_assoc d₁ d₂ d₃).symm
      (TensorIdx.appendEquiv d₁ (d₂ ++ d₃) (α₁, TensorIdx.appendEquiv d₂ d₃ (β₁, γ₁))) =
      TensorIdx.appendEquiv (d₁ ++ d₂) d₃ (TensorIdx.appendEquiv d₁ d₂ (α₁, β₁), γ₁) := by
    rw [← TensorIdx.appendEquiv_assoc]; simp
  rw [cast_toMatrix, hcast₀, hcast₁, fuseFreq_toMatrix_appendEquiv, fuseFreq_toMatrix_appendEquiv,
    fuseFreq_toMatrix_appendEquiv, fuseFreq_toMatrix_appendEquiv]
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff]
  by_cases hα : α₀ = α₁ <;> by_cases hβ : β₀ = β₁ <;> by_cases hγ : γ₀ = γ₁ <;>
    simp [hα, hβ, hγ, add_assoc]

/-- Left identity law for `0 : NatFreqTensor []` under `fuseFreq`. -/
theorem fuseFreq_zero_left {d : List ℕ} (A : NatFreqTensor d) :
    cast (List.nil_append d) (fuseFreq (0 : NatFreqTensor []) A) = A := by
  ext α β
  rw [cast_toMatrix, ← TensorIdx.appendEquiv_nil_left, ← TensorIdx.appendEquiv_nil_left,
    fuseFreq_toMatrix_appendEquiv, toMatrix_zero]
  simp

/-- Right identity law for `0 : NatFreqTensor []` under `fuseFreq`. -/
theorem fuseFreq_zero_right {d : List ℕ} (A : NatFreqTensor d) :
    cast (List.append_nil d) (fuseFreq A (0 : NatFreqTensor [])) = A := by
  ext α β
  rw [cast_toMatrix, ← TensorIdx.appendEquiv_nil_right, ← TensorIdx.appendEquiv_nil_right,
    fuseFreq_toMatrix_appendEquiv, toMatrix_zero]
  simp

/-- Fusion of real natural frequency tensors is real. -/
theorem IsRealFreq.fuseFreq {d₁ d₂ : List ℕ} {A₁ : NatFreqTensor d₁} {A₂ : NatFreqTensor d₂}
    (h₁ : IsRealFreq A₁) (h₂ : IsRealFreq A₂) : IsRealFreq (NatFreqTensor.fuseFreq A₁ A₂) := by
  intro μ ν
  rw [fuseFreq_def, Complex.add_im]
  split_ifs <;> simp [h₁.im_eq_zero, h₂.im_eq_zero]

end NatFreqTensor

/-! ### 4. Coupling Strength Tensors (`CouplingTensor`) -/

/-- A rank-`m` real coupling strength tensor `𝔎 = (κ_{i_*})_{i_* ∈ {0, 1}^m}`. -/
abbrev CouplingTensor (m : ℕ) : Type :=
  (Fin m → Bool) → ℝ

/-- The all-ones binary multi-index `𝟏_m = (1, ..., 1) ∈ {0, 1}^m`. -/
def onesVec (m : ℕ) : Fin m → Bool :=
  fun _ ↦ true

@[simp] theorem onesVec_apply (m : ℕ) (i : Fin m) : onesVec m i = true := rfl

namespace CouplingTensor

/-- Equivalence transporting coupling strength tensors along `m₁ = m₂`. -/
def cast {m₁ m₂ : ℕ} (h : m₁ = m₂) : CouplingTensor m₁ ≃ CouplingTensor m₂ where
  toFun K i := K (fun a ↦ i (Fin.cast h a))
  invFun K i := K (fun b ↦ i (Fin.cast h.symm b))
  left_inv _ := by subst h; rfl
  right_inv _ := by subst h; rfl

@[simp] theorem cast_apply {m₁ m₂ : ℕ} (h : m₁ = m₂) (K : CouplingTensor m₁)
    (i : Fin m₂ → Bool) : cast h K i = K (fun a ↦ i (Fin.cast h a)) := rfl
@[simp] theorem cast_rfl {m : ℕ} (K : CouplingTensor m) : cast rfl K = K := rfl
@[simp] theorem cast_symm {m₁ m₂ : ℕ} (h : m₁ = m₂) : (cast h).symm = cast h.symm := rfl
@[simp] theorem cast_cast {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃)
    (K : CouplingTensor m₁) : cast h₂ (cast h₁ K) = cast (h₁.trans h₂) K := by subst h₁ h₂; rfl

end CouplingTensor

private theorem finAdd_eq_onesVec_iff {m₁ m₂ : ℕ} (i : Fin (m₁ + m₂) → Bool) :
    i = onesVec (m₁ + m₂) ↔
      (fun a ↦ i (Fin.castAdd m₂ a)) = onesVec m₁ ∧
        (fun b ↦ i (Fin.natAdd m₁ b)) = onesVec m₂ := by
  simp only [funext_iff, onesVec_apply]
  exact ⟨fun h ↦ ⟨fun a ↦ h _, fun b ↦ h _⟩,
    fun ⟨h₁, h₂⟩ x ↦ Fin.addCases (fun a ↦ h₁ a) (fun b ↦ h₂ b) x⟩

/-- Fusion `𝔎¹ ⋆_c 𝔎²` of coupling strength tensors (Definition 4.1(iii), `\eqref{D-18-1}`). -/
def fuseCoupling {m₁ m₂ : ℕ} (K₁ : CouplingTensor m₁) (K₂ : CouplingTensor m₂) :
    CouplingTensor (m₁ + m₂) := fun i ↦
  let j : Fin m₁ → Bool := fun a ↦ i (Fin.castAdd m₂ a)
  let k : Fin m₂ → Bool := fun b ↦ i (Fin.natAdd m₁ b)
  if j ≠ onesVec m₁ ∧ k = onesVec m₂ then K₁ j
  else if j = onesVec m₁ ∧ k ≠ onesVec m₂ then K₂ k
  else if j = onesVec m₁ ∧ k = onesVec m₂ then K₁ (onesVec m₁) + K₂ (onesVec m₂)
  else 0

/-- Explicit piecewise formula defining `fuseCoupling`. -/
theorem fuseCoupling_def {m₁ m₂ : ℕ} (K₁ : CouplingTensor m₁) (K₂ : CouplingTensor m₂)
    (i : Fin (m₁ + m₂) → Bool) :
    fuseCoupling K₁ K₂ i =
      let j : Fin m₁ → Bool := fun a ↦ i (Fin.castAdd m₂ a)
      let k : Fin m₂ → Bool := fun b ↦ i (Fin.natAdd m₁ b)
      if j ≠ onesVec m₁ ∧ k = onesVec m₂ then K₁ j
      else if j = onesVec m₁ ∧ k ≠ onesVec m₂ then K₂ k
      else if j = onesVec m₁ ∧ k = onesVec m₂ then K₁ (onesVec m₁) + K₂ (onesVec m₂)
      else 0 := rfl

/-- Compact Kronecker-delta form of `fuseCoupling` (Definition 4.1(iii), repaired index `k_*`). -/
theorem fuseCoupling_eq_kronecker {m₁ m₂ : ℕ}
    (K₁ : CouplingTensor m₁) (K₂ : CouplingTensor m₂) (i : Fin (m₁ + m₂) → Bool) :
    fuseCoupling K₁ K₂ i =
      (if (fun b ↦ i (Fin.natAdd m₁ b)) = onesVec m₂ then
        K₁ (fun a ↦ i (Fin.castAdd m₂ a)) else 0) +
      (if (fun a ↦ i (Fin.castAdd m₂ a)) = onesVec m₁ then
        K₂ (fun b ↦ i (Fin.natAdd m₁ b)) else 0) := by
  by_cases hj : (fun a ↦ i (Fin.castAdd m₂ a)) = onesVec m₁ <;>
    by_cases hk : (fun b ↦ i (Fin.natAdd m₁ b)) = onesVec m₂ <;>
    simp [fuseCoupling, hj, hk]

/-- Left rank-cast compatibility for `fuseCoupling`. -/
theorem fuseCoupling_cast_left {m₁ m₁' m₂ : ℕ} (h : m₁ = m₁')
    (K₁ : CouplingTensor m₁) (K₂ : CouplingTensor m₂) :
    fuseCoupling (CouplingTensor.cast h K₁) K₂ =
      CouplingTensor.cast (congrArg (· + m₂) h) (fuseCoupling K₁ K₂) := by subst h; rfl

/-- Right rank-cast compatibility for `fuseCoupling`. -/
theorem fuseCoupling_cast_right {m₁ m₂ m₂' : ℕ} (h : m₂ = m₂')
    (K₁ : CouplingTensor m₁) (K₂ : CouplingTensor m₂) :
    fuseCoupling K₁ (CouplingTensor.cast h K₂) =
      CouplingTensor.cast (congrArg (m₁ + ·) h) (fuseCoupling K₁ K₂) := by subst h; rfl

/-- Associativity of `fuseCoupling` (Lemma 5.1). -/
theorem fuseCoupling_assoc {m₁ m₂ m₃ : ℕ}
    (K₁ : CouplingTensor m₁) (K₂ : CouplingTensor m₂) (K₃ : CouplingTensor m₃) :
    CouplingTensor.cast (Nat.add_assoc m₁ m₂ m₃) (fuseCoupling (fuseCoupling K₁ K₂) K₃) =
      fuseCoupling K₁ (fuseCoupling K₂ K₃) := by
  ext i
  let j₁ : Fin m₁ → Bool := fun a ↦ i (Fin.castAdd (m₂ + m₃) a)
  let j₂ : Fin m₂ → Bool := fun b ↦ i (Fin.natAdd m₁ (Fin.castAdd m₃ b))
  let j₃ : Fin m₃ → Bool := fun c ↦ i (Fin.natAdd m₁ (Fin.natAdd m₂ c))
  have hcast_left :
      (fun x : Fin (m₁ + m₂) ↦ i (Fin.cast (Nat.add_assoc m₁ m₂ m₃) (Fin.castAdd m₃ x))) =
        Fin.append j₁ j₂ := by
    ext x
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) x
    · simp only [Fin.append_left, j₁]; congr 1
    · simp only [Fin.append_right, j₂]; congr 1
  have hcast_right :
      (fun c : Fin m₃ ↦ i (Fin.cast (Nat.add_assoc m₁ m₂ m₃) (Fin.natAdd (m₁ + m₂) c))) = j₃ := by
    ext c; congr 1; ext; simp [Nat.add_assoc]
  have hright_tail :
      (fun y : Fin (m₂ + m₃) ↦ i (Fin.natAdd m₁ y)) = Fin.append j₂ j₃ := by
    ext y; refine Fin.addCases (fun b ↦ ?_) (fun c ↦ ?_) y <;>
      simp [Fin.append_left, Fin.append_right, j₂, j₃]
  have hleft_head : (fun a : Fin m₁ ↦ i (Fin.castAdd (m₂ + m₃) a)) = j₁ := rfl
  conv_lhs => rw [CouplingTensor.cast_apply, fuseCoupling_eq_kronecker, hcast_left, hcast_right,
    fuseCoupling_eq_kronecker K₁ K₂ (Fin.append j₁ j₂)]
  conv_rhs => rw [fuseCoupling_eq_kronecker, hleft_head, hright_tail,
    fuseCoupling_eq_kronecker K₂ K₃ (Fin.append j₂ j₃)]
  have hj₁₂ : Fin.append j₁ j₂ = onesVec (m₁ + m₂) ↔ j₁ = onesVec m₁ ∧ j₂ = onesVec m₂ := by
    rw [finAdd_eq_onesVec_iff]; simp [Fin.append_left, Fin.append_right]
  have hj₂₃ : Fin.append j₂ j₃ = onesVec (m₂ + m₃) ↔ j₂ = onesVec m₂ ∧ j₃ = onesVec m₃ := by
    rw [finAdd_eq_onesVec_iff]; simp [Fin.append_left, Fin.append_right]
  have hones : ∀ m, (fun _ : Fin m ↦ true) = onesVec m := fun _ ↦ rfl
  simp only [Fin.append_left, Fin.append_right, hj₁₂, hj₂₃]
  by_cases h1 : j₁ = onesVec m₁ <;> by_cases h2 : j₂ = onesVec m₂ <;>
    by_cases h3 : j₃ = onesVec m₃ <;> simp [h1, h2, h3, add_assoc, hones]

/-- Left identity law for `0 : CouplingTensor 0` under `fuseCoupling`. -/
theorem fuseCoupling_zero_left {m : ℕ} (K : CouplingTensor m) :
    CouplingTensor.cast (Nat.zero_add m) (fuseCoupling (0 : CouplingTensor 0) K) = K := by
  ext i
  rw [CouplingTensor.cast_apply, fuseCoupling_eq_kronecker]
  have h0 : (fun a : Fin 0 ↦ i (Fin.cast (Nat.zero_add m) (Fin.castAdd m a))) = onesVec 0 := by
    ext a; exact Fin.elim0 a
  have hm : (fun b : Fin m ↦ i (Fin.cast (Nat.zero_add m) (Fin.natAdd 0 b))) = i := by
    ext b; congr 1; ext; simp
  rw [h0, hm]; simp

/-- Right identity law for `0 : CouplingTensor 0` under `fuseCoupling`. -/
theorem fuseCoupling_zero_right {m : ℕ} (K : CouplingTensor m) :
    CouplingTensor.cast (Nat.add_zero m) (fuseCoupling K (0 : CouplingTensor 0)) = K := by
  ext i
  rw [CouplingTensor.cast_apply, fuseCoupling_eq_kronecker]
  have hm : (fun a : Fin m ↦ i (Fin.cast (Nat.add_zero m) (Fin.castAdd 0 a))) = i := by ext a; rfl
  have h0 : (fun b : Fin 0 ↦ i (Fin.cast (Nat.add_zero m) (Fin.natAdd m b))) = onesVec 0 := by
    ext b; exact Fin.elim0 b
  rw [h0, hm]; simp

/-! ### 5. Characteristic Symbols and Monoid Structure (`CharSymbol`) -/

/-- Characteristic symbol `𝕮 = (d, 𝔎, {A_j}, {T_j^0})` for an `N`-particle Cauchy problem of
the Lohe tensor model (Definitions 3.2 and 3.3). -/
structure CharSymbol (N : ℕ) where
  /-- Size vector `d = (d₁, ..., d_m)`. -/
  size : List ℕ
  /-- Coupling strength tensor `𝔎 ∈ ℝ^{2^m}`. -/
  coupling : CouplingTensor size.length
  /-- Natural frequency tensors `{A_j}_{j ∈ Fin N}`. -/
  freq : Fin N → NatFreqTensor size
  /-- Initial tensor configuration `{T_j^0}_{j ∈ Fin N}`. -/
  init : Fin N → TensorSpace size
  /-- Unit Frobenius norm condition `‖T_j^0‖_F = 1` for every particle `j`. -/
  init_norm : ∀ j, ‖init j‖ = 1

namespace CharSymbol

/-- Extensionality criterion for characteristic symbols via canonical shape transports. -/
theorem ext {N : ℕ} {C₁ C₂ : CharSymbol N}
    (hsize : C₁.size = C₂.size)
    (hcoupling : CouplingTensor.cast (congrArg List.length hsize) C₁.coupling = C₂.coupling)
    (hfreq : ∀ j, NatFreqTensor.cast hsize (C₁.freq j) = C₂.freq j)
    (hinit : ∀ j, TensorSpace.cast hsize (C₁.init j) = C₂.init j) :
    C₁ = C₂ := by
  rcases C₁ with ⟨s₁, K₁, A₁, T₁, hT₁⟩
  rcases C₂ with ⟨s₂, K₂, A₂, T₂, hT₂⟩
  dsimp only at hsize hcoupling hfreq hinit
  subst hsize
  simp only [CouplingTensor.cast_rfl, NatFreqTensor.cast_rfl, TensorSpace.cast_rfl]
    at hcoupling hfreq hinit
  subst hcoupling
  obtain rfl : A₁ = A₂ := funext hfreq
  obtain rfl : T₁ = T₂ := funext hinit
  rfl

/-- The tensor rank `m = dim(d)` of a characteristic symbol. -/
def rank {N : ℕ} (C : CharSymbol N) : ℕ := C.size.length

/-- Definitional equality `C.rank = C.size.length`. -/
theorem rank_def {N : ℕ} (C : CharSymbol N) : C.rank = C.size.length := rfl

/-- Normalization predicate requiring every dimension entry `d_i` to satisfy `2 ≤ d_i`
(Section 3.1). -/
def IsNormalized {N : ℕ} (C : CharSymbol N) : Prop := ∀ d ∈ C.size, 2 ≤ d

/-- Definitional unfolding of `CharSymbol.IsNormalized`. -/
theorem isNormalized_def {N : ℕ} (C : CharSymbol N) :
    C.IsNormalized ↔ ∀ d ∈ C.size, 2 ≤ d := Iff.rfl

/-- Each dimension entry of a normalized characteristic symbol is at least `2`. -/
theorem IsNormalized.le_of_mem {N : ℕ} {C : CharSymbol N} (hC : C.IsNormalized)
    {d : ℕ} (hd : d ∈ C.size) : 2 ≤ d := hC d hd

/-- Each dimension entry of a normalized characteristic symbol is positive. -/
theorem IsNormalized.pos_of_mem {N : ℕ} {C : CharSymbol N} (hC : C.IsNormalized)
    {d : ℕ} (hd : d ∈ C.size) : 0 < d := lt_of_lt_of_le (by omega) (hC d hd)

/-- A normalized characteristic symbol has a nonempty multi-index set. -/
theorem IsNormalized.nonempty_tensorIdx {N : ℕ} {C : CharSymbol N} (hC : C.IsNormalized) :
    Nonempty (TensorIdx C.size) :=
  TensorIdx.nonempty_iff_forall_pos.mpr fun _ hd ↦ hC.pos_of_mem hd

/-- A characteristic symbol is real when all its natural frequency tensors and initial
configurations have real entries (Definition 3.3 in Section 6.0). -/
def IsReal {N : ℕ} (C : CharSymbol N) : Prop :=
  (∀ j, (C.freq j).IsRealFreq) ∧ (∀ j, TensorSpace.IsRealTensor (C.init j))

/-- Definitional unfolding of `CharSymbol.IsReal`. -/
theorem isReal_def {N : ℕ} (C : CharSymbol N) :
    C.IsReal ↔ (∀ j, (C.freq j).IsRealFreq) ∧ (∀ j, TensorSpace.IsRealTensor (C.init j)) :=
  Iff.rfl

/-- Every natural frequency tensor of a real characteristic symbol is real. -/
theorem IsReal.isRealFreq {N : ℕ} {C : CharSymbol N} (hC : C.IsReal) (j : Fin N) :
    (C.freq j).IsRealFreq := hC.1 j

/-- Every initial tensor of a real characteristic symbol is real. -/
theorem IsReal.isRealTensor {N : ℕ} {C : CharSymbol N} (hC : C.IsReal) (j : Fin N) :
    TensorSpace.IsRealTensor (C.init j) := hC.2 j

/-- The identity characteristic symbol `𝕮_e = (∅, 0, {0}, {1})` (Proposition 5.3). -/
def identity {N : ℕ} : CharSymbol N where
  size := []
  coupling := 0
  freq := fun _ ↦ 0
  init := fun _ ↦ TensorSpace.tensorOne
  init_norm := fun _ ↦ TensorSpace.norm_tensorOne

/-- Binary fusion `𝕮₁ ⋆ 𝕮₂` of two characteristic symbols (Definition 4.2). -/
def fuse {N : ℕ} (C₁ C₂ : CharSymbol N) : CharSymbol N where
  size := C₁.size ++ C₂.size
  coupling :=
    CouplingTensor.cast (@List.length_append _ C₁.size C₂.size).symm
      (fuseCoupling C₁.coupling C₂.coupling)
  freq j := NatFreqTensor.fuseFreq (C₁.freq j) (C₂.freq j)
  init j := TensorSpace.tensorProd (C₁.init j) (C₂.init j)
  init_norm j := by rw [TensorSpace.norm_tensorProd, C₁.init_norm j, C₂.init_norm j, mul_one]

/-- Identity element `1 = CharSymbol.identity`. -/
instance (N : ℕ) : One (CharSymbol N) := ⟨identity⟩

/-- Fusion multiplication `C₁ * C₂ = C₁.fuse C₂`. -/
instance (N : ℕ) : Mul (CharSymbol N) := ⟨fuse⟩

/-- Definitional equality `(1 : CharSymbol N) = identity`. -/
theorem one_def {N : ℕ} : (1 : CharSymbol N) = identity := rfl

/-- Definitional equality `C₁ * C₂ = C₁.fuse C₂`. -/
theorem mul_def {N : ℕ} (C₁ C₂ : CharSymbol N) : C₁ * C₂ = C₁.fuse C₂ := rfl

@[simp] theorem size_one (N : ℕ) : (1 : CharSymbol N).size = [] := rfl
@[simp] theorem size_mul {N : ℕ} (C₁ C₂ : CharSymbol N) :
    (C₁ * C₂).size = C₁.size ++ C₂.size := rfl
@[simp] theorem rank_one (N : ℕ) : (1 : CharSymbol N).rank = 0 := rfl
@[simp] theorem rank_mul {N : ℕ} (C₁ C₂ : CharSymbol N) :
    (C₁ * C₂).rank = C₁.rank + C₂.rank := List.length_append
@[simp] theorem freq_one {N : ℕ} (j : Fin N) : (1 : CharSymbol N).freq j = 0 := rfl
@[simp] theorem freq_mul {N : ℕ} (C₁ C₂ : CharSymbol N) (j : Fin N) :
    (C₁ * C₂).freq j = NatFreqTensor.fuseFreq (C₁.freq j) (C₂.freq j) := rfl
@[simp] theorem init_one {N : ℕ} (j : Fin N) :
    (1 : CharSymbol N).init j = TensorSpace.tensorOne := rfl
@[simp] theorem init_mul {N : ℕ} (C₁ C₂ : CharSymbol N) (j : Fin N) :
    (C₁ * C₂).init j = TensorSpace.tensorProd (C₁.init j) (C₂.init j) := rfl
@[simp] theorem coupling_one {N : ℕ} : (1 : CharSymbol N).coupling = 0 := rfl
@[simp] theorem coupling_mul {N : ℕ} (C₁ C₂ : CharSymbol N) :
    (C₁ * C₂).coupling =
      CouplingTensor.cast (@List.length_append _ C₁.size C₂.size).symm
        (fuseCoupling C₁.coupling C₂.coupling) := rfl

/-- Monoid structure on characteristic symbols under fusion (Propositions 5.1 and 5.3). -/
instance (N : ℕ) : Monoid (CharSymbol N) where
  mul_assoc C₁ C₂ C₃ := by
    refine CharSymbol.ext (List.append_assoc C₁.size C₂.size C₃.size) ?_ ?_ ?_
    · change CouplingTensor.cast (congrArg List.length (List.append_assoc C₁.size C₂.size C₃.size))
          ((C₁ * C₂) * C₃).coupling = (C₁ * (C₂ * C₃)).coupling
      dsimp only [mul_def, fuse]
      rw [fuseCoupling_cast_left, fuseCoupling_cast_right]
      simp only [CouplingTensor.cast_cast]
      rw [← fuseCoupling_assoc C₁.coupling C₂.coupling C₃.coupling, CouplingTensor.cast_cast]
    · intro j; exact NatFreqTensor.fuseFreq_assoc (C₁.freq j) (C₂.freq j) (C₃.freq j)
    · intro j; exact TensorSpace.tensorProd_assoc (C₁.init j) (C₂.init j) (C₃.init j)
  one_mul C := by
    refine CharSymbol.ext (List.nil_append C.size) ?_ ?_ ?_
    · change CouplingTensor.cast (congrArg List.length (List.nil_append C.size))
          (1 * C).coupling = C.coupling
      simp only [coupling_mul, coupling_one, size_one]
      exact fuseCoupling_zero_left C.coupling
    · intro j; exact NatFreqTensor.fuseFreq_zero_left (C.freq j)
    · intro j; exact TensorSpace.tensorProd_one_left (C.init j)
  mul_one C := by
    refine CharSymbol.ext (List.append_nil C.size) ?_ ?_ ?_
    · change CouplingTensor.cast (congrArg List.length (List.append_nil C.size))
          (C * 1).coupling = C.coupling
      simp only [coupling_mul, coupling_one, size_one]
      exact fuseCoupling_zero_right C.coupling
    · intro j; exact NatFreqTensor.fuseFreq_zero_right (C.freq j)
    · intro j; exact TensorSpace.tensorProd_one_right (C.init j)

/-- Uniqueness of the two-sided identity in the monoid of characteristic symbols
(Proposition 5.3). -/
theorem eq_one_of_isTwoSidedIdentity {N : ℕ} (E : CharSymbol N)
    (hE : ∀ C : CharSymbol N, E * C = C ∧ C * E = C) : E = 1 := by
  rw [← mul_one E]
  exact (hE 1).1

/-- The identity characteristic symbol is real. -/
theorem isReal_one (N : ℕ) : (1 : CharSymbol N).IsReal :=
  ⟨fun _ ↦ NatFreqTensor.isRealFreq_zero [], fun _ ↦ TensorSpace.isRealTensor_tensorOne⟩

/-- Closure of real characteristic symbols under binary fusion (Proposition 5.2). -/
theorem IsReal.fuse {N : ℕ} {C₁ C₂ : CharSymbol N}
    (h₁ : C₁.IsReal) (h₂ : C₂.IsReal) : (C₁ * C₂).IsReal :=
  ⟨fun j ↦ (h₁.isRealFreq j).fuseFreq (h₂.isRealFreq j),
    fun j ↦ (h₁.isRealTensor j).tensorProd (h₂.isRealTensor j)⟩

/-- Closure of real characteristic symbols under finite iterated fusion (Proposition 5.2). -/
theorem IsReal.listProd {N : ℕ} (L : List (CharSymbol N))
    (hL : ∀ C ∈ L, C.IsReal) : L.prod.IsReal := by
  induction L with
  | nil => simpa using isReal_one N
  | cons C rest ih =>
    rw [List.prod_cons]
    exact (hL C List.mem_cons_self).fuse (ih fun D hD ↦ hL D (List.mem_cons_of_mem C hD))

/-- The identity characteristic symbol is vacuously normalized. -/
theorem isNormalized_one (N : ℕ) : (1 : CharSymbol N).IsNormalized :=
  fun _ hd ↦ by simp at hd

/-- Closure of normalized characteristic symbols under fusion. -/
theorem IsNormalized.fuse {N : ℕ} {C₁ C₂ : CharSymbol N}
    (h₁ : C₁.IsNormalized) (h₂ : C₂.IsNormalized) : (C₁ * C₂).IsNormalized := by
  intro d hd
  rw [size_mul, List.mem_append] at hd
  rcases hd with hd₁ | hd₂
  · exact h₁ d hd₁
  · exact h₂ d hd₂

/-- A fused characteristic symbol is normalized iff both factors are normalized. -/
theorem isNormalized_mul_iff {N : ℕ} (C₁ C₂ : CharSymbol N) :
    (C₁ * C₂).IsNormalized ↔ C₁.IsNormalized ∧ C₂.IsNormalized := by
  refine ⟨fun h ↦ ⟨fun d hd ↦ h d ?_, fun d hd ↦ h d ?_⟩, fun h ↦ h.1.fuse h.2⟩ <;>
    simp [hd]

/-- Closure of normalized characteristic symbols under finite iterated fusion. -/
theorem IsNormalized.listProd {N : ℕ} (L : List (CharSymbol N))
    (hL : ∀ C ∈ L, C.IsNormalized) : L.prod.IsNormalized := by
  induction L with
  | nil => simpa using isNormalized_one N
  | cons C rest ih =>
    rw [List.prod_cons]
    exact (hL C List.mem_cons_self).fuse (ih fun D hD ↦ hL D (List.mem_cons_of_mem C hD))

end CharSymbol

end Papers.arxiv_2112_14272
