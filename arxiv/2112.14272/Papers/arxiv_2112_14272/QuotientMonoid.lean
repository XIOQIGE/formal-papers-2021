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

public import Papers.arxiv_2112_14272.IndexShuffling

/-!
# Equivalence Quotient Monoid of Characteristic Symbols

This module formalizes index-shuffling equivalence classes and the commutative quotient monoid
`(CharSymbolQuot N, *)` from Section 5.5 of Seung-Yeal Ha, Dohyun Kim, and Hansol Park,
*An algebraic approach for the weak coupling of multiple Lohe tensor models* (`arXiv:2112.14272v1`).

## Main declarations

- `Papers.arxiv_2112_14272.CharSymbol.Equiv`, `Papers.arxiv_2112_14272.charSymbolSetoid`,
  `Papers.arxiv_2112_14272.CharSymbolQuot`:
  equivalence relation `C₁ ~ C₂` by index shuffling and quotient type `𝔇 / ~`.
- `Papers.arxiv_2112_14272.sumPerm`, `Papers.arxiv_2112_14272.CharSymbol.mul_shuffle_sumPerm`:
  block-sum permutation compatibility `(C₁ * C₂)^(σ₁ ⊗ σ₂) = C₁^σ₁ * C₂^σ₂`.
- `Papers.arxiv_2112_14272.blockSwapPerm`,
  `Papers.arxiv_2112_14272.CharSymbol.mul_shuffle_blockSwap`:
  block-swap commutativity `(C₁ * C₂)^(blockSwapPerm) = C₂ * C₁`.
- `Papers.arxiv_2112_14272.CharSymbolQuot.instCommMonoid`:
  commutative monoid structure on `CharSymbolQuot N`.

## Source correspondence

- `main.tex` Section 5.5 (`\label{L3.2}`, lines 1704–1835).

## Source discrepancy notes

- In Lemma 3.2 (`main.tex` line 1738), `\sigma_1 \otimes \sigma_2` writes `m_2 + \sigma_2(i - m_1)`
  instead of `m_1 + \sigma_2(i - m_1)`; `sumPerm` uses the offset `m_1`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 1. Equivalence Classes and Block-Sum Compatibility (Section 5.5) -/

/-- Equivalence relation `C₁ ~ C₂` on characteristic symbols via index shuffling. -/
def CharSymbol.Equiv {N : ℕ} (C₁ C₂ : CharSymbol N) : Prop :=
  ∃ σ : Equiv.Perm (Fin C₁.rank), C₁.shuffle σ = C₂

theorem CharSymbol.equiv_def {N : ℕ} (C₁ C₂ : CharSymbol N) :
    C₁.Equiv C₂ ↔ ∃ σ : Equiv.Perm (Fin C₁.rank), C₁.shuffle σ = C₂ := Iff.rfl
theorem CharSymbol.Equiv.refl {N : ℕ} (C : CharSymbol N) : C.Equiv C :=
  ⟨1, CharSymbol.shuffle_one C⟩
theorem CharSymbol.Equiv.symm {N : ℕ} {C₁ C₂ : CharSymbol N} (h : C₁.Equiv C₂) :
    C₂.Equiv C₁ := by
  rcases h with ⟨σ, rfl⟩
  refine ⟨permCast (CharSymbol.shuffle_rank C₁ σ).symm σ.symm, ?_⟩
  rw [CharSymbol.shuffle_shuffle]
  have hmul : permCast (CharSymbol.shuffle_rank C₁ σ)
      (permCast (CharSymbol.shuffle_rank C₁ σ).symm σ.symm) * σ = 1 := by ext i; simp
  rw [hmul, CharSymbol.shuffle_one]
theorem CharSymbol.Equiv.trans {N : ℕ} {C₁ C₂ C₃ : CharSymbol N}
    (h₁₂ : C₁.Equiv C₂) (h₂₃ : C₂.Equiv C₃) : C₁.Equiv C₃ := by
  rcases h₁₂ with ⟨σ₁, rfl⟩; rcases h₂₃ with ⟨σ₂, rfl⟩
  exact ⟨permCast (CharSymbol.shuffle_rank C₁ σ₁) σ₂ * σ₁,
    (CharSymbol.shuffle_shuffle C₁ σ₁ σ₂).symm⟩
theorem CharSymbol.equivalence (N : ℕ) : Equivalence (@CharSymbol.Equiv N) :=
  ⟨CharSymbol.Equiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid of index-shuffling equivalence on `CharSymbol N`. -/
def charSymbolSetoid (N : ℕ) : Setoid (CharSymbol N) where
  r := CharSymbol.Equiv
  iseqv := CharSymbol.equivalence N

/-- Quotient monoid `CharSymbolQuot N = 𝔇 / ~` of characteristic symbols up to index shuffling. -/
abbrev CharSymbolQuot (N : ℕ) : Type := Quotient (charSymbolSetoid N)

/-- Block-sum permutation `σ₁ ⊗ σ₂` on `Fin (m₁ + m₂)`. -/
def sumPerm {m₁ m₂ : ℕ} (σ₁ : Equiv.Perm (Fin m₁)) (σ₂ : Equiv.Perm (Fin m₂)) :
    Equiv.Perm (Fin (m₁ + m₂)) :=
  Equiv.permCongr finSumFinEquiv (Equiv.sumCongr σ₁ σ₂)

@[simp] theorem sumPerm_castAdd {m₁ m₂ : ℕ} (σ₁ : Equiv.Perm (Fin m₁))
    (σ₂ : Equiv.Perm (Fin m₂)) (a : Fin m₁) :
    sumPerm σ₁ σ₂ (Fin.castAdd m₂ a) = Fin.castAdd m₂ (σ₁ a) := by
  simp [sumPerm, Equiv.permCongr_apply]
@[simp] theorem sumPerm_natAdd {m₁ m₂ : ℕ} (σ₁ : Equiv.Perm (Fin m₁))
    (σ₂ : Equiv.Perm (Fin m₂)) (b : Fin m₂) :
    sumPerm σ₁ σ₂ (Fin.natAdd m₁ b) = Fin.natAdd m₁ (σ₂ b) := by
  simp [sumPerm, Equiv.permCongr_apply]
@[simp] theorem sumPerm_symm {m₁ m₂ : ℕ} (σ₁ : Equiv.Perm (Fin m₁)) (σ₂ : Equiv.Perm (Fin m₂)) :
    (sumPerm σ₁ σ₂).symm = sumPerm σ₁.symm σ₂.symm := by
  refine Equiv.ext fun i ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
    rw [Equiv.symm_apply_eq] <;> simp

theorem shuffleSize_append (d₁ d₂ : List ℕ) (σ₁ : Equiv.Perm (Fin d₁.length))
    (σ₂ : Equiv.Perm (Fin d₂.length)) :
    shuffleSize (d₁ ++ d₂) (permCast List.length_append.symm (sumPerm σ₁ σ₂)) =
      shuffleSize d₁ σ₁ ++ shuffleSize d₂ σ₂ := by
  refine shuffleSize_eq_of (by simp) fun i ↦ ?_
  by_cases hi : i.1 < d₁.length
  · let a : Fin d₁.length := ⟨i.1, hi⟩
    have hia : i = Fin.cast List.length_append.symm (Fin.castAdd d₂.length a) := Fin.ext rfl
    rw [hia]
    simp [List.getElem_append_left a.2]
  · let b : Fin d₂.length :=
      ⟨i.1 - d₁.length, by have hi2 : i.1 < d₁.length + d₂.length := (by simpa using i.2); omega⟩
    have hib : i = Fin.cast List.length_append.symm (Fin.natAdd d₁.length b) :=
      Fin.ext (by simp [b]; omega)
    rw [hib]
    simp [List.getElem_append_right (Nat.le_add_right d₁.length b.1)]

theorem TensorIdx.shuffle_appendEquiv {d₁ d₂ : List ℕ} (σ₁ : Equiv.Perm (Fin d₁.length))
    (σ₂ : Equiv.Perm (Fin d₂.length)) (α : TensorIdx d₁) (β : TensorIdx d₂) :
    TensorIdx.shuffle (permCast List.length_append.symm (sumPerm σ₁ σ₂))
        (appendEquiv d₁ d₂ (α, β)) =
      TensorIdx.cast (shuffleSize_append d₁ d₂ σ₁ σ₂).symm
        (appendEquiv (shuffleSize d₁ σ₁) (shuffleSize d₂ σ₂) (shuffle σ₁ α, shuffle σ₂ β)) := by
  refine shuffle_eq_cast (shuffleSize_append d₁ d₂ σ₁ σ₂) _ _ fun i ↦ ?_
  by_cases hi : i.1 < d₁.length
  · let a : Fin d₁.length := ⟨i.1, hi⟩
    have hia : i = Fin.cast List.length_append.symm (Fin.castAdd d₂.length a) := Fin.ext rfl
    rw [hia]
    simp only [appendEquiv_apply_val, permCast_apply, Fin.cast_cast, Fin.val_castAdd, Fin.val_cast]
    rw [List.getElem_append_left (by simp [length_val]),
      List.getElem_append_left (by simp [length_val]),
      shuffle_apply_getElem (hi := by simp)]
    simp
  · let b : Fin d₂.length :=
      ⟨i.1 - d₁.length, by have hi2 : i.1 < d₁.length + d₂.length := (by simpa using i.2); omega⟩
    have hib : i = Fin.cast List.length_append.symm (Fin.natAdd d₁.length b) :=
      Fin.ext (by simp [b]; omega)
    rw [hib]
    simp only [appendEquiv_apply_val, permCast_apply, Fin.cast_cast, Fin.val_natAdd, Fin.val_cast]
    rw [List.getElem_append_right (by simp [length_val]),
      List.getElem_append_right (by simp [length_val])]
    simp only [length_val, shuffleSize_length, Nat.add_sub_cancel_left]
    rw [shuffle_apply_getElem (hi := by simp)]; simp

/-- Shuffled product extensionality for `(C₁ * C₂).shuffle σ = D₁ * D₂`. -/
theorem CharSymbol.ext_shuffle_mul_prod {N : ℕ} {C₁ C₂ D₁ D₂ : CharSymbol N}
    {σ : Equiv.Perm (Fin (C₁ * C₂).rank)}
    (σ' : Equiv.Perm (Fin (C₁.size ++ C₂.size).length))
    (hσ : permCast (C₁ * C₂).rank_def σ = σ')
    (hsize : shuffleSize (C₁.size ++ C₂.size) σ' = D₁.size ++ D₂.size)
    (hc : ∀ i : Fin (D₁.size ++ D₂.size).length → Bool,
      CouplingTensor.cast List.length_append.symm (fuseCoupling C₁.coupling C₂.coupling)
        (fun a ↦ i (Fin.cast ((shuffleSize_length _ σ').symm.trans
          (congrArg List.length hsize)) (σ' a))) =
        CouplingTensor.cast List.length_append.symm (fuseCoupling D₁.coupling D₂.coupling) i)
    (hf : ∀ j (α β : TensorIdx (D₁.size ++ D₂.size)),
      (NatFreqTensor.fuseFreq (C₁.freq j) (C₂.freq j)).toMatrix
        ((TensorIdx.shuffle σ').symm (TensorIdx.cast hsize.symm α))
        ((TensorIdx.shuffle σ').symm (TensorIdx.cast hsize.symm β)) =
        (NatFreqTensor.fuseFreq (D₁.freq j) (D₂.freq j)).toMatrix α β)
    (hi : ∀ j (α : TensorIdx (D₁.size ++ D₂.size)),
      (TensorSpace.tensorProd (C₁.init j) (C₂.init j))
        ((TensorIdx.shuffle σ').symm (TensorIdx.cast hsize.symm α)) =
        (TensorSpace.tensorProd (D₁.init j) (D₂.init j)) α) :
    (C₁ * C₂).shuffle σ = D₁ * D₂ := by
  let σ'' : Equiv.Perm (Fin (C₁ * C₂).size.length) := permCast (C₁ * C₂).rank_def σ
  have hsize' : shuffleSize (C₁ * C₂).size σ'' = (D₁ * D₂).size := by
    rw [CharSymbol.size_mul D₁ D₂]
    have hs : shuffleSize (C₁ * C₂).size σ'' = shuffleSize (C₁.size ++ C₂.size) σ' := by
      have hlen : (shuffleSize (C₁ * C₂).size σ'').length =
          (shuffleSize (C₁.size ++ C₂.size) σ').length := by
        rw [shuffleSize_length, shuffleSize_length, CharSymbol.size_mul]
      refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ ?_
      rw [shuffleSize_getElem, shuffleSize_getElem]
      have hp : (σ''.symm ⟨j, shuffleSize_length (C₁ * C₂).size σ'' ▸ hj₁⟩).1 =
          (σ'.symm ⟨j, shuffleSize_length (C₁.size ++ C₂.size) σ' ▸ hj₂⟩).1 :=
        congrArg (fun p : Equiv.Perm (Fin (C₁.size ++ C₂.size).length) ↦
          (p.symm ⟨j, shuffleSize_length (C₁.size ++ C₂.size) σ' ▸ hj₂⟩).1) hσ
      have hget : ∀ k₁ k₂ : ℕ, k₁ = k₂ → (hk₁ : k₁ < (C₁ * C₂).size.length) →
          (hk₂ : k₂ < (C₁.size ++ C₂.size).length) →
          (C₁ * C₂).size[k₁]'hk₁ = (C₁.size ++ C₂.size)[k₂]'hk₂ := by
        rintro k₁ k₂ rfl _ _; rfl
      exact hget _ _ hp _ _
    exact hs.trans hsize
  have hidx : ∀ γ : TensorIdx (D₁ * D₂).size,
      (TensorIdx.shuffle σ'').symm (TensorIdx.cast hsize'.symm γ) =
        (TensorIdx.shuffle σ').symm
          (TensorIdx.cast hsize.symm (TensorIdx.cast (CharSymbol.size_mul D₁ D₂) γ)) := by
    intro γ; apply TensorIdx.ext_getElem; intro r
    let r' : Fin (C₁.size ++ C₂.size).length :=
      Fin.cast (congrArg List.length (CharSymbol.size_mul C₁ C₂)) r
    have hr₁ : (σ'' r).1 < (shuffleSize (C₁ * C₂).size σ'').length := by
      rw [shuffleSize_length]; exact (σ'' r).2
    have hr₂ : (σ' r').1 < (shuffleSize (C₁.size ++ C₂.size) σ').length := by
      rw [shuffleSize_length]; exact (σ' r').2
    have hr₃ : (σ' r').1 < (D₁.size ++ D₂.size).length :=
      congrArg List.length hsize ▸ hr₂
    have hp : (σ'' r).1 = (σ' r').1 :=
      congrArg (fun p : Equiv.Perm (Fin (C₁.size ++ C₂.size).length) ↦ (p r').1) hσ
    have hL1 := TensorIdx.shuffle_symm_getElem σ'' (TensorIdx.cast hsize'.symm γ) r.1 r.2
    have hL2 := TensorIdx.cast_getElem hsize'.symm γ (σ'' r).1 hr₁
    have hR1 := TensorIdx.shuffle_symm_getElem σ'
      (TensorIdx.cast hsize.symm (TensorIdx.cast (CharSymbol.size_mul D₁ D₂) γ)) r'.1 r'.2
    have hR2 := TensorIdx.cast_getElem hsize.symm
      (TensorIdx.cast (CharSymbol.size_mul D₁ D₂) γ) (σ' r').1 hr₂
    have hR3 := TensorIdx.cast_getElem (CharSymbol.size_mul D₁ D₂) γ (σ' r').1 hr₃
    have hmid : γ.1[(σ'' r).1]'(by rw [γ.length_val, ← hsize']; exact hr₁) =
        γ.1[(σ' r').1]'(by rw [γ.length_val, CharSymbol.size_mul]; exact hr₃) :=
      congrArg (fun k : Fin γ.1.length ↦ γ.1[k.1]'k.2)
        (Fin.ext (a := ⟨(σ'' r).1, by rw [γ.length_val, ← hsize']; exact hr₁⟩)
          (b := ⟨(σ' r').1, by rw [γ.length_val, CharSymbol.size_mul]; exact hr₃⟩) hp)
    exact hL1.trans (hL2.trans (hmid.trans (hR1.trans (hR2.trans hR3)).symm))
  refine CharSymbol.ext_shuffle σ'' rfl hsize' (fun i ↦ ?_) (fun j α β ↦ ?_) (fun j α ↦ ?_)
  · let i' : Fin (D₁.size ++ D₂.size).length → Bool :=
      fun a ↦ i (Fin.cast (congrArg List.length (CharSymbol.size_mul D₁ D₂).symm) a)
    have harg : (fun a : Fin (C₁ * C₂).size.length ↦
          i (Fin.cast ((shuffleSize_length _ σ'').symm.trans (congrArg List.length hsize'))
            (σ'' a))) =
        (fun a : Fin (C₁.size ++ C₂.size).length ↦
          i' (Fin.cast ((shuffleSize_length _ σ').symm.trans (congrArg List.length hsize))
            (σ' a))) := by
      ext a
      have hp : (σ'' a).1 = (σ' a).1 :=
        congrArg (fun p : Equiv.Perm (Fin (C₁.size ++ C₂.size).length) ↦ (p a).1) hσ
      dsimp only [i']
      exact congrArg i (Fin.ext (by simp only [Fin.val_cast]; exact hp))
    have hL : (C₁ * C₂).coupling
          (fun a ↦ i (Fin.cast ((shuffleSize_length _ σ'').symm.trans (congrArg List.length hsize'))
            (σ'' a))) =
        CouplingTensor.cast List.length_append.symm (fuseCoupling C₁.coupling C₂.coupling)
          (fun a ↦ i' (Fin.cast ((shuffleSize_length _ σ').symm.trans (congrArg List.length hsize))
            (σ' a))) := by
      rw [CharSymbol.coupling_mul C₁ C₂]; exact congrArg _ harg
    have hR : CouplingTensor.cast List.length_append.symm
        (fuseCoupling D₁.coupling D₂.coupling) i' = (D₁ * D₂).coupling i := rfl
    exact (hL.trans (hc i')).trans hR
  · rw [CharSymbol.freq_mul C₁ C₂ j, hidx α, hidx β]
    have hR : (NatFreqTensor.fuseFreq (D₁.freq j) (D₂.freq j)).toMatrix
        (TensorIdx.cast (CharSymbol.size_mul D₁ D₂) α)
        (TensorIdx.cast (CharSymbol.size_mul D₁ D₂) β) = ((D₁ * D₂).freq j).toMatrix α β := rfl
    exact (hf j (TensorIdx.cast (CharSymbol.size_mul D₁ D₂) α)
      (TensorIdx.cast (CharSymbol.size_mul D₁ D₂) β)).trans hR
  · rw [CharSymbol.init_mul C₁ C₂ j, hidx α]
    have hR : (TensorSpace.tensorProd (D₁.init j) (D₂.init j))
        (TensorIdx.cast (CharSymbol.size_mul D₁ D₂) α) = (D₁ * D₂).init j α := rfl
    exact (hi j (TensorIdx.cast (CharSymbol.size_mul D₁ D₂) α)).trans hR

private lemma permCast_sumPerm_castAdd {m₁ m₂ k : ℕ} (h : m₁ + m₂ = k)
    (σ₁ : Equiv.Perm (Fin m₁)) (σ₂ : Equiv.Perm (Fin m₂)) (a : Fin m₁) :
    permCast h (sumPerm σ₁ σ₂) (Fin.cast h (Fin.castAdd m₂ a)) =
      Fin.cast h (Fin.castAdd m₂ (σ₁ a)) := by
  simp

private lemma permCast_sumPerm_natAdd {m₁ m₂ k : ℕ} (h : m₁ + m₂ = k)
    (σ₁ : Equiv.Perm (Fin m₁)) (σ₂ : Equiv.Perm (Fin m₂)) (b : Fin m₂) :
    permCast h (sumPerm σ₁ σ₂) (Fin.cast h (Fin.natAdd m₁ b)) =
      Fin.cast h (Fin.natAdd m₁ (σ₂ b)) := by
  simp

/-- Lemma 3.2: `(C₁ * C₂)^(σ₁ ⊗ σ₂) = C₁^σ₁ * C₂^σ₂`. -/
theorem CharSymbol.mul_shuffle_sumPerm {N : ℕ} (C₁ C₂ : CharSymbol N)
    (σ₁ : Equiv.Perm (Fin C₁.rank)) (σ₂ : Equiv.Perm (Fin C₂.rank)) :
    (C₁ * C₂).shuffle (permCast (rank_mul C₁ C₂).symm
        (sumPerm (permCast C₁.rank_def σ₁) (permCast C₂.rank_def σ₂))) =
      C₁.shuffle σ₁ * C₂.shuffle σ₂ := by
  let σ₁' := permCast C₁.rank_def σ₁
  let σ₂' := permCast C₂.rank_def σ₂
  let σ' := permCast List.length_append.symm (sumPerm σ₁' σ₂')
  have hsize : shuffleSize (C₁.size ++ C₂.size) σ' =
      (C₁.shuffle σ₁).size ++ (C₂.shuffle σ₂).size :=
    (shuffleSize_append C₁.size C₂.size σ₁' σ₂').trans
      (congrArg₂ List.append (CharSymbol.shuffle_size C₁ σ₁).symm
        (CharSymbol.shuffle_size C₂ σ₂).symm)
  have hL₁ : (C₁.shuffle σ₁).size.length = C₁.size.length := CharSymbol.shuffle_rank C₁ σ₁
  have hL₂ : (C₂.shuffle σ₂).size.length = C₂.size.length := CharSymbol.shuffle_rank C₂ σ₂
  refine CharSymbol.ext_shuffle_mul_prod σ'
    (by ext a; simp only [σ', permCast_apply, Fin.val_cast]; rfl)
    hsize (fun i ↦ ?_) (fun j α β ↦ ?_) (fun j α ↦ ?_)
  · rw [CouplingTensor.cast_apply, CouplingTensor.cast_apply, fuseCoupling_eq_kronecker,
      fuseCoupling_eq_kronecker]
    have hC1 : ∀ g, (C₁.shuffle σ₁).coupling g =
        C₁.coupling (fun a ↦ g (Fin.cast hL₁.symm (σ₁' a))) :=
      fun _ ↦ rfl
    have hC2 : ∀ g, (C₂.shuffle σ₂).coupling g =
        C₂.coupling (fun b ↦ g (Fin.cast hL₂.symm (σ₂' b))) :=
      fun _ ↦ rfl
    have hσcast : ∀ a : Fin C₁.size.length,
        σ' (Fin.cast List.length_append.symm (Fin.castAdd C₂.size.length a)) =
          Fin.cast List.length_append.symm (Fin.castAdd C₂.size.length (σ₁' a)) :=
      permCast_sumPerm_castAdd List.length_append.symm σ₁' σ₂'
    have hσnat : ∀ b : Fin C₂.size.length,
        σ' (Fin.cast List.length_append.symm (Fin.natAdd C₁.size.length b)) =
          Fin.cast List.length_append.symm (Fin.natAdd C₁.size.length (σ₂' b)) :=
      permCast_sumPerm_natAdd List.length_append.symm σ₁' σ₂'
    congr 1
    · have hcond :
          ((fun b : Fin C₂.size.length ↦
              i (Fin.cast ((shuffleSize_length _ σ').symm.trans (congrArg List.length hsize))
                (σ' (Fin.cast List.length_append.symm (Fin.natAdd C₁.size.length b))))) =
            onesVec C₂.size.length) ↔
          ((fun b : Fin (C₂.shuffle σ₂).size.length ↦
              i (Fin.cast List.length_append.symm
                (Fin.natAdd (C₁.shuffle σ₁).size.length b))) =
            onesVec (C₂.shuffle σ₂).size.length) := by
        simp only [funext_iff, onesVec_apply]
        refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
        · have hb := h (σ₂'.symm (Fin.cast hL₂ b))
          rw [hσnat] at hb
          have harg :
              Fin.cast ((shuffleSize_length _ σ').symm.trans (congrArg List.length hsize))
                (Fin.cast List.length_append.symm
                  (Fin.natAdd C₁.size.length (σ₂' (σ₂'.symm (Fin.cast hL₂ b))))) =
              Fin.cast List.length_append.symm (Fin.natAdd (C₁.shuffle σ₁).size.length b) := by
            apply Fin.ext
            simp only [Fin.val_cast, Fin.val_natAdd, Equiv.apply_symm_apply, hL₁]
          exact congrArg i harg ▸ hb
        · have hb := h (Fin.cast hL₂.symm (σ₂' b))
          rw [hσnat]
          have harg :
              Fin.cast List.length_append.symm
                (Fin.natAdd (C₁.shuffle σ₁).size.length (Fin.cast hL₂.symm (σ₂' b))) =
              Fin.cast ((shuffleSize_length _ σ').symm.trans (congrArg List.length hsize))
                (Fin.cast List.length_append.symm (Fin.natAdd C₁.size.length (σ₂' b))) := by
            apply Fin.ext
            simp only [Fin.val_cast, Fin.val_natAdd, hL₁]
          exact congrArg i harg ▸ hb
      by_cases h1 :
          (fun b : Fin C₂.size.length ↦
              i (Fin.cast ((shuffleSize_length _ σ').symm.trans (congrArg List.length hsize))
                (σ' (Fin.cast List.length_append.symm (Fin.natAdd C₁.size.length b))))) =
            onesVec C₂.size.length
      · have h2 := hcond.mp h1
        simp only [h1, h2, ↓reduceIte, hC1]
        refine congrArg C₁.coupling (funext fun a ↦ congrArg i (Fin.ext ?_))
        rw [hσcast]
        simp only [Fin.val_cast, Fin.val_castAdd]
      · have h2 : ¬((fun b : Fin (C₂.shuffle σ₂).size.length ↦
              i (Fin.cast List.length_append.symm
                (Fin.natAdd (C₁.shuffle σ₁).size.length b))) =
            onesVec (C₂.shuffle σ₂).size.length) := mt hcond.mpr h1
        simp only [h1, h2, ↓reduceIte]
    · have hcond :
          ((fun a : Fin C₁.size.length ↦
              i (Fin.cast ((shuffleSize_length _ σ').symm.trans (congrArg List.length hsize))
                (σ' (Fin.cast List.length_append.symm (Fin.castAdd C₂.size.length a))))) =
            onesVec C₁.size.length) ↔
          ((fun a : Fin (C₁.shuffle σ₁).size.length ↦
              i (Fin.cast List.length_append.symm
                (Fin.castAdd (C₂.shuffle σ₂).size.length a))) =
            onesVec (C₁.shuffle σ₁).size.length) := by
        simp only [funext_iff, onesVec_apply]
        refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
        · have ha := h (σ₁'.symm (Fin.cast hL₁ a))
          rw [hσcast] at ha
          have harg :
              Fin.cast ((shuffleSize_length _ σ').symm.trans (congrArg List.length hsize))
                (Fin.cast List.length_append.symm
                  (Fin.castAdd C₂.size.length (σ₁' (σ₁'.symm (Fin.cast hL₁ a))))) =
              Fin.cast List.length_append.symm (Fin.castAdd (C₂.shuffle σ₂).size.length a) := by
            apply Fin.ext
            simp only [Fin.val_cast, Fin.val_castAdd, Equiv.apply_symm_apply]
          exact congrArg i harg ▸ ha
        · have ha := h (Fin.cast hL₁.symm (σ₁' a))
          rw [hσcast]
          have harg :
              Fin.cast List.length_append.symm
                (Fin.castAdd (C₂.shuffle σ₂).size.length (Fin.cast hL₁.symm (σ₁' a))) =
              Fin.cast ((shuffleSize_length _ σ').symm.trans (congrArg List.length hsize))
                (Fin.cast List.length_append.symm (Fin.castAdd C₂.size.length (σ₁' a))) := by
            apply Fin.ext
            simp only [Fin.val_cast, Fin.val_castAdd]
          exact congrArg i harg ▸ ha
      by_cases h1 :
          (fun a : Fin C₁.size.length ↦
              i (Fin.cast ((shuffleSize_length _ σ').symm.trans (congrArg List.length hsize))
                (σ' (Fin.cast List.length_append.symm (Fin.castAdd C₂.size.length a))))) =
            onesVec C₁.size.length
      · have h2 := hcond.mp h1
        simp only [h1, h2, ↓reduceIte, hC2]
        refine congrArg C₂.coupling (funext fun b ↦ congrArg i (Fin.ext ?_))
        rw [hσnat]
        simp only [Fin.val_cast, Fin.val_natAdd, hL₁]
      · have h2 : ¬((fun a : Fin (C₁.shuffle σ₁).size.length ↦
              i (Fin.cast List.length_append.symm
                (Fin.castAdd (C₂.shuffle σ₂).size.length a))) =
            onesVec (C₁.shuffle σ₁).size.length) := mt hcond.mpr h1
        simp only [h1, h2, ↓reduceIte]
  · obtain ⟨⟨α₀, β₀⟩, rfl⟩ := (TensorIdx.appendEquiv _ _).surjective α
    obtain ⟨⟨α₁, β₁⟩, rfl⟩ := (TensorIdx.appendEquiv _ _).surjective β
    obtain ⟨α₀', hα₀'⟩ := (TensorIdx.shuffle σ₁').surjective
      (TensorIdx.cast (CharSymbol.shuffle_size C₁ σ₁) α₀)
    obtain ⟨α₁', hα₁'⟩ := (TensorIdx.shuffle σ₁').surjective
      (TensorIdx.cast (CharSymbol.shuffle_size C₁ σ₁) α₁)
    obtain ⟨β₀', hβ₀'⟩ := (TensorIdx.shuffle σ₂').surjective
      (TensorIdx.cast (CharSymbol.shuffle_size C₂ σ₂) β₀)
    obtain ⟨β₁', hβ₁'⟩ := (TensorIdx.shuffle σ₂').surjective
      (TensorIdx.cast (CharSymbol.shuffle_size C₂ σ₂) β₁)
    have hs : ∀ (x : TensorIdx C₁.size) (y : TensorIdx C₂.size),
        (TensorIdx.shuffle σ').symm (TensorIdx.cast hsize.symm
          (TensorIdx.appendEquiv (C₁.shuffle σ₁).size (C₂.shuffle σ₂).size
            (TensorIdx.cast (CharSymbol.shuffle_size C₁ σ₁).symm (TensorIdx.shuffle σ₁' x),
             TensorIdx.cast (CharSymbol.shuffle_size C₂ σ₂).symm (TensorIdx.shuffle σ₂' y)))) =
        TensorIdx.appendEquiv C₁.size C₂.size (x, y) := fun x y ↦ by
      have hcast : TensorIdx.cast hsize.symm
          (TensorIdx.appendEquiv (C₁.shuffle σ₁).size (C₂.shuffle σ₂).size
            (TensorIdx.cast (CharSymbol.shuffle_size C₁ σ₁).symm (TensorIdx.shuffle σ₁' x),
             TensorIdx.cast (CharSymbol.shuffle_size C₂ σ₂).symm (TensorIdx.shuffle σ₂' y))) =
          TensorIdx.cast (shuffleSize_append C₁.size C₂.size σ₁' σ₂').symm
            (TensorIdx.appendEquiv (shuffleSize C₁.size σ₁') (shuffleSize C₂.size σ₂')
              (TensorIdx.shuffle σ₁' x, TensorIdx.shuffle σ₂' y)) := by
        ext1; rfl
      rw [hcast, ← TensorIdx.shuffle_appendEquiv]; simp [σ']
    have hα₀ : α₀ = TensorIdx.cast (CharSymbol.shuffle_size C₁ σ₁).symm
        (TensorIdx.shuffle σ₁' α₀') := by
      apply TensorIdx.ext; rw [TensorIdx.cast_val, hα₀', TensorIdx.cast_val]
    have hα₁ : α₁ = TensorIdx.cast (CharSymbol.shuffle_size C₁ σ₁).symm
        (TensorIdx.shuffle σ₁' α₁') := by
      apply TensorIdx.ext; rw [TensorIdx.cast_val, hα₁', TensorIdx.cast_val]
    have hβ₀ : β₀ = TensorIdx.cast (CharSymbol.shuffle_size C₂ σ₂).symm
        (TensorIdx.shuffle σ₂' β₀') := by
      apply TensorIdx.ext; rw [TensorIdx.cast_val, hβ₀', TensorIdx.cast_val]
    have hβ₁ : β₁ = TensorIdx.cast (CharSymbol.shuffle_size C₂ σ₂).symm
        (TensorIdx.shuffle σ₂' β₁') := by
      apply TensorIdx.ext; rw [TensorIdx.cast_val, hβ₁', TensorIdx.cast_val]
    have hfreq1 : ∀ x y : TensorIdx (C₁.shuffle σ₁).size,
        ((C₁.shuffle σ₁).freq j).toMatrix x y =
          (C₁.freq j).toMatrix
            ((TensorIdx.shuffle σ₁').symm (TensorIdx.cast (CharSymbol.shuffle_size C₁ σ₁) x))
            ((TensorIdx.shuffle σ₁').symm (TensorIdx.cast (CharSymbol.shuffle_size C₁ σ₁) y)) :=
      fun _ _ ↦ rfl
    have hfreq2 : ∀ x y : TensorIdx (C₂.shuffle σ₂).size,
        ((C₂.shuffle σ₂).freq j).toMatrix x y =
          (C₂.freq j).toMatrix
            ((TensorIdx.shuffle σ₂').symm (TensorIdx.cast (CharSymbol.shuffle_size C₂ σ₂) x))
            ((TensorIdx.shuffle σ₂').symm (TensorIdx.cast (CharSymbol.shuffle_size C₂ σ₂) y)) :=
      fun _ _ ↦ rfl
    have hα_eq : (α₀ = α₁) ↔ (α₀' = α₁') := by
      constructor
      · intro h; subst h; exact (TensorIdx.shuffle σ₁').injective (hα₀'.trans hα₁'.symm)
      · intro h; rw [hα₀, hα₁, h]
    have hβ_eq : (β₀ = β₁) ↔ (β₀' = β₁') := by
      constructor
      · intro h; subst h; exact (TensorIdx.shuffle σ₂').injective (hβ₀'.trans hβ₁'.symm)
      · intro h; rw [hβ₀, hβ₁, h]
    conv_lhs =>
      rw [hα₀, hα₁, hβ₀, hβ₁, hs α₀' β₀', hs α₁' β₁', NatFreqTensor.fuseFreq_toMatrix_appendEquiv]
    conv_rhs =>
      rw [NatFreqTensor.fuseFreq_toMatrix_appendEquiv, hfreq1, hfreq2, ← hα₀', ← hα₁', ← hβ₀',
        ← hβ₁', Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
    simp only [hα_eq, hβ_eq]
  · obtain ⟨⟨α₀, β₀⟩, rfl⟩ := (TensorIdx.appendEquiv _ _).surjective α
    obtain ⟨α₀', hα₀'⟩ := (TensorIdx.shuffle σ₁').surjective
      (TensorIdx.cast (CharSymbol.shuffle_size C₁ σ₁) α₀)
    obtain ⟨β₀', hβ₀'⟩ := (TensorIdx.shuffle σ₂').surjective
      (TensorIdx.cast (CharSymbol.shuffle_size C₂ σ₂) β₀)
    have hs : (TensorIdx.shuffle σ').symm (TensorIdx.cast hsize.symm
        (TensorIdx.appendEquiv (C₁.shuffle σ₁).size (C₂.shuffle σ₂).size
          (TensorIdx.cast (CharSymbol.shuffle_size C₁ σ₁).symm (TensorIdx.shuffle σ₁' α₀'),
           TensorIdx.cast (CharSymbol.shuffle_size C₂ σ₂).symm (TensorIdx.shuffle σ₂' β₀')))) =
        TensorIdx.appendEquiv C₁.size C₂.size (α₀', β₀') := by
      have hcast : TensorIdx.cast hsize.symm
          (TensorIdx.appendEquiv (C₁.shuffle σ₁).size (C₂.shuffle σ₂).size
            (TensorIdx.cast (CharSymbol.shuffle_size C₁ σ₁).symm (TensorIdx.shuffle σ₁' α₀'),
             TensorIdx.cast (CharSymbol.shuffle_size C₂ σ₂).symm (TensorIdx.shuffle σ₂' β₀'))) =
          TensorIdx.cast (shuffleSize_append C₁.size C₂.size σ₁' σ₂').symm
            (TensorIdx.appendEquiv (shuffleSize C₁.size σ₁') (shuffleSize C₂.size σ₂')
              (TensorIdx.shuffle σ₁' α₀', TensorIdx.shuffle σ₂' β₀')) := by
        ext1; rfl
      rw [hcast, ← TensorIdx.shuffle_appendEquiv]; simp [σ']
    have hα₀ : α₀ = TensorIdx.cast (CharSymbol.shuffle_size C₁ σ₁).symm
        (TensorIdx.shuffle σ₁' α₀') := by
      apply TensorIdx.ext; rw [TensorIdx.cast_val, hα₀', TensorIdx.cast_val]
    have hβ₀ : β₀ = TensorIdx.cast (CharSymbol.shuffle_size C₂ σ₂).symm
        (TensorIdx.shuffle σ₂' β₀') := by
      apply TensorIdx.ext; rw [TensorIdx.cast_val, hβ₀', TensorIdx.cast_val]
    have hinit1 : ∀ x : TensorIdx (C₁.shuffle σ₁).size,
        (C₁.shuffle σ₁).init j x = C₁.init j
          ((TensorIdx.shuffle σ₁').symm (TensorIdx.cast (CharSymbol.shuffle_size C₁ σ₁) x)) :=
      fun _ ↦ rfl
    have hinit2 : ∀ y : TensorIdx (C₂.shuffle σ₂).size,
        (C₂.shuffle σ₂).init j y = C₂.init j
          ((TensorIdx.shuffle σ₂').symm (TensorIdx.cast (CharSymbol.shuffle_size C₂ σ₂) y)) :=
      fun _ ↦ rfl
    conv_lhs => rw [hα₀, hβ₀, hs, TensorSpace.tensorProd_apply_appendEquiv]
    conv_rhs =>
      rw [TensorSpace.tensorProd_apply_appendEquiv, hinit1, hinit2, ← hα₀', ← hβ₀',
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem CharSymbol.Equiv.mul {N : ℕ} {C₁ C₁' C₂ C₂' : CharSymbol N}
    (h₁ : C₁.Equiv C₁') (h₂ : C₂.Equiv C₂') : (C₁ * C₂).Equiv (C₁' * C₂') := by
  rcases h₁ with ⟨σ₁, rfl⟩; rcases h₂ with ⟨σ₂, rfl⟩
  exact ⟨_, CharSymbol.mul_shuffle_sumPerm C₁ C₂ σ₁ σ₂⟩

/-! ### 2. Block Swap and Commutative Quotient Monoid (Section 5.5) -/

/-- Block-swap permutation on `Fin (m₁ + m₂)` interchanging the first `m₁` and last `m₂`
coordinates. -/
def blockSwapPerm (m₁ m₂ : ℕ) : Equiv.Perm (Fin (m₁ + m₂)) :=
  (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m₁) (Fin m₂)).trans finSumFinEquiv)).trans
    (finCongr (Nat.add_comm m₂ m₁))

@[simp] theorem blockSwapPerm_castAdd {m₁ m₂ : ℕ} (a : Fin m₁) :
    blockSwapPerm m₁ m₂ (Fin.castAdd m₂ a) = Fin.cast (Nat.add_comm m₂ m₁) (Fin.natAdd m₂ a) := by
  simp [blockSwapPerm]
@[simp] theorem blockSwapPerm_natAdd {m₁ m₂ : ℕ} (b : Fin m₂) :
    blockSwapPerm m₁ m₂ (Fin.natAdd m₁ b) = Fin.cast (Nat.add_comm m₂ m₁) (Fin.castAdd m₁ b) := by
  simp [blockSwapPerm]

theorem shuffleSize_blockSwap (d₁ d₂ : List ℕ) :
    shuffleSize (d₁ ++ d₂) (permCast List.length_append.symm (blockSwapPerm d₁.length d₂.length)) =
      d₂ ++ d₁ := by
  refine shuffleSize_eq_of (by simp [Nat.add_comm]) fun i ↦ ?_
  by_cases hi : i.1 < d₁.length
  · let a : Fin d₁.length := ⟨i.1, hi⟩
    have hia : i = Fin.cast List.length_append.symm (Fin.castAdd d₂.length a) := Fin.ext rfl
    rw [hia]
    simp [List.getElem_append_left a.2]
  · let b : Fin d₂.length :=
      ⟨i.1 - d₁.length, by have hi2 : i.1 < d₁.length + d₂.length := (by simpa using i.2); omega⟩
    have hib : i = Fin.cast List.length_append.symm (Fin.natAdd d₁.length b) :=
      Fin.ext (by simp [b]; omega)
    rw [hib]
    simp [List.getElem_append_right (Nat.le_add_right d₁.length b.1), List.getElem_append_left b.2]

theorem TensorIdx.shuffle_blockSwap {d₁ d₂ : List ℕ} (α : TensorIdx d₁) (β : TensorIdx d₂) :
    TensorIdx.shuffle (permCast List.length_append.symm (blockSwapPerm d₁.length d₂.length))
        (appendEquiv d₁ d₂ (α, β)) =
      TensorIdx.cast (shuffleSize_blockSwap d₁ d₂).symm (appendEquiv d₂ d₁ (β, α)) := by
  refine shuffle_eq_cast (shuffleSize_blockSwap d₁ d₂) _ _ fun i ↦ ?_
  by_cases hi : i.1 < d₁.length
  · let a : Fin d₁.length := ⟨i.1, hi⟩
    have hia : i = Fin.cast List.length_append.symm (Fin.castAdd d₂.length a) := Fin.ext rfl
    rw [hia]
    simp only [appendEquiv_apply_val, permCast_apply, Fin.cast_cast, Fin.val_cast, Fin.val_castAdd]
    rw [List.getElem_append_left (by simp [length_val]),
      List.getElem_append_right (by simp [length_val])]
    simp [length_val]
  · let b : Fin d₂.length :=
      ⟨i.1 - d₁.length, by have hi2 : i.1 < d₁.length + d₂.length := (by simpa using i.2); omega⟩
    have hib : i = Fin.cast List.length_append.symm (Fin.natAdd d₁.length b) :=
      Fin.ext (by simp [b]; omega)
    rw [hib]
    simp only [appendEquiv_apply_val, permCast_apply, Fin.cast_cast, Fin.val_cast, Fin.val_natAdd]
    rw [List.getElem_append_right (by simp [length_val]),
      List.getElem_append_left (by simp [length_val])]
    simp [length_val]

/-- Commutativity up to shuffling: `(C₁ * C₂)^(blockSwapPerm) = C₂ * C₁`. -/
theorem CharSymbol.mul_shuffle_blockSwap {N : ℕ} (C₁ C₂ : CharSymbol N) :
    (C₁ * C₂).shuffle (permCast (rank_mul C₁ C₂).symm
        (blockSwapPerm C₁.rank C₂.rank)) = C₂ * C₁ := by
  let σ' := permCast List.length_append.symm (blockSwapPerm C₁.size.length C₂.size.length)
  have hsize : shuffleSize (C₁.size ++ C₂.size) σ' = C₂.size ++ C₁.size :=
    shuffleSize_blockSwap C₁.size C₂.size
  refine CharSymbol.ext_shuffle_mul_prod σ'
    (by ext a; simp only [σ', permCast_apply, Fin.val_cast]; rfl)
    hsize (fun i ↦ ?_) (fun j α β ↦ ?_) (fun j α ↦ ?_)
  · simp only [CouplingTensor.cast_apply, fuseCoupling_eq_kronecker]
    have hL1 : ∀ (a : Fin C₁.size.length),
        Fin.cast ((shuffleSize_length _ σ').symm.trans (congrArg List.length hsize))
          (σ' (Fin.cast List.length_append.symm (Fin.castAdd C₂.size.length a))) =
          Fin.cast List.length_append.symm (Fin.natAdd C₂.size.length a) :=
      fun a ↦ Fin.ext (by simp [σ', add_comm])
    have hL2 : ∀ (b : Fin C₂.size.length),
        Fin.cast ((shuffleSize_length _ σ').symm.trans (congrArg List.length hsize))
          (σ' (Fin.cast List.length_append.symm (Fin.natAdd C₁.size.length b))) =
          Fin.cast List.length_append.symm (Fin.castAdd C₁.size.length b) :=
      fun b ↦ Fin.ext (by simp [σ'])
    simp_rw [hL1, hL2]
    rw [add_comm]
  · obtain ⟨⟨β₀, α₀⟩, rfl⟩ := (TensorIdx.appendEquiv C₂.size C₁.size).surjective α
    obtain ⟨⟨β₁, α₁⟩, rfl⟩ := (TensorIdx.appendEquiv C₂.size C₁.size).surjective β
    have hs : ∀ (x : TensorIdx C₂.size) (y : TensorIdx C₁.size),
        (TensorIdx.shuffle σ').symm (TensorIdx.cast hsize.symm
          (TensorIdx.appendEquiv C₂.size C₁.size (x, y))) =
        TensorIdx.appendEquiv C₁.size C₂.size (y, x) := fun x y ↦ by
      dsimp only [σ']
      rw [← TensorIdx.shuffle_blockSwap]
      exact Equiv.symm_apply_apply _ _
    rw [hs, hs]
    simp only [NatFreqTensor.fuseFreq_toMatrix_appendEquiv, add_comm]
  · obtain ⟨⟨β₀, α₀⟩, rfl⟩ := (TensorIdx.appendEquiv C₂.size C₁.size).surjective α
    have hs : (TensorIdx.shuffle σ').symm (TensorIdx.cast hsize.symm
        (TensorIdx.appendEquiv C₂.size C₁.size (β₀, α₀))) =
        TensorIdx.appendEquiv C₁.size C₂.size (α₀, β₀) := by
      dsimp only [σ']
      rw [← TensorIdx.shuffle_blockSwap]
      exact Equiv.symm_apply_apply _ _
    rw [hs]
    simp only [TensorSpace.tensorProd_apply_appendEquiv, mul_comm]

theorem CharSymbol.mul_comm_equiv {N : ℕ} (C₁ C₂ : CharSymbol N) :
    (C₁ * C₂).Equiv (C₂ * C₁) := ⟨_, CharSymbol.mul_shuffle_blockSwap C₁ C₂⟩

namespace CharSymbolQuot

/-- Quotient representative map `C ↦ [C]_~`. -/
def mk {N : ℕ} (C : CharSymbol N) : CharSymbolQuot N := Quotient.mk (charSymbolSetoid N) C

instance (N : ℕ) : One (CharSymbolQuot N) := ⟨mk 1⟩
instance (N : ℕ) : Mul (CharSymbolQuot N) :=
  ⟨Quotient.map₂ (· * ·) fun _ _ h₁ _ _ h₂ ↦ CharSymbol.Equiv.mul h₁ h₂⟩

@[simp] theorem mk_one (N : ℕ) : (1 : CharSymbolQuot N) = mk 1 := rfl
@[simp] theorem mk_mul {N : ℕ} (C₁ C₂ : CharSymbol N) : mk (C₁ * C₂) = mk C₁ * mk C₂ := rfl
@[simp] theorem mk_eq_iff {N : ℕ} (C₁ C₂ : CharSymbol N) : mk C₁ = mk C₂ ↔ C₁.Equiv C₂ :=
  Quotient.eq (r := charSymbolSetoid N)

/-- `(CharSymbolQuot N, ⋆_~)` is a commutative monoid (Section 5.5). -/
instance (N : ℕ) : CommMonoid (CharSymbolQuot N) where
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun a b c ↦ by
    change mk ((a * b) * c) = mk (a * (b * c)); rw [mul_assoc]
  one_mul x := Quotient.inductionOn x fun a ↦ by change mk (1 * a) = mk a; rw [one_mul]
  mul_one x := Quotient.inductionOn x fun a ↦ by change mk (a * 1) = mk a; rw [mul_one]
  mul_comm x y := Quotient.inductionOn₂ x y fun a b ↦
    Quotient.sound (CharSymbol.mul_comm_equiv a b)

@[simp] theorem mk_listProd {N : ℕ} (L : List (CharSymbol N)) :
    mk L.prod = (L.map mk).prod := by
  induction L with | nil => rfl | cons C rest ih => simp [ih]

end CharSymbolQuot

end Papers.arxiv_2112_14272
