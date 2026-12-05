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

public import Papers.arxiv_2112_14272.LoheTensorModel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.GroupTheory.Perm.Basic

/-!
# Index Shuffling Operators and Solution Covariance

This module formalizes index-shuffling operators on multi-indices, tensor spaces, natural
frequency tensors, coupling tensors, characteristic symbols, and Lohe tensor ODE solutions from
Section 5.5 of Seung-Yeal Ha, Dohyun Kim, and Hansol Park, *An algebraic approach for the weak
coupling of multiple Lohe tensor models* (`arXiv:2112.14272v1`).

## Main declarations

- `Papers.arxiv_2112_14272.permCast`, `Papers.arxiv_2112_14272.shuffleSize`:
  permutation transport and shuffled size vectors `d^σ`.
- `Papers.arxiv_2112_14272.TensorIdx.shuffle`, `Papers.arxiv_2112_14272.TensorSpace.shuffle`,
  `Papers.arxiv_2112_14272.NatFreqTensor.shuffle`,
  `Papers.arxiv_2112_14272.CouplingTensor.shuffle`,
  `Papers.arxiv_2112_14272.CharSymbol.shuffle`:
  induced index-shuffling operators on all components of a characteristic symbol.
- `Papers.arxiv_2112_14272.IsLoheTensorODE.shuffle`,
  `Papers.arxiv_2112_14272.IsLoheTensorSol.shuffle`,
  `Papers.arxiv_2112_14272.IsLoheTensorSol.eq_shuffle_of_shuffle_eq`:
  covariance lemma and symmetry corollary for solutions to symmetric characteristic symbols.

## Source correspondence

- `main.tex` Section 5.5 (lines 1558–1702).

## Source discrepancy notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2112_14272

/-- Entrywise constructor for `List.Forall₂ (· < ·)`. -/
theorem forall₂_lt_of_getElem {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (hlt : ∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i] < l₂[i]) :
    List.Forall₂ (· < ·) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons _ _ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons _ _ =>
      exact .cons (hlt 0 (by simp) (by simp))
        (ih (by simpa using hlen) fun i h₁ h₂ ↦
          hlt (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂))

/-- Entrywise destructor for `List.Forall₂ (· < ·)`. -/
theorem forall₂_lt_getElem {l₁ l₂ : List ℕ} (h : List.Forall₂ (· < ·) l₁ l₂)
    {i : ℕ} (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i] < l₂[i] := by
  induction h generalizing i with
  | nil => simp at h₁
  | cons hab _ ih =>
    cases i with
    | zero => exact hab
    | succ n => exact ih (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

/-! ### 1. Index Shuffling Operators (Section 5.5) -/

/-- Transport of a permutation along a rank equality `m₁ = m₂`. -/
def permCast {m₁ m₂ : ℕ} (h : m₁ = m₂) (σ : Equiv.Perm (Fin m₁)) : Equiv.Perm (Fin m₂) :=
  Equiv.permCongr (finCongr h) σ

@[simp] theorem permCast_apply {m₁ m₂ : ℕ} (h : m₁ = m₂) (σ : Equiv.Perm (Fin m₁)) (i : Fin m₂) :
    permCast h σ i = Fin.cast h (σ (Fin.cast h.symm i)) := rfl
@[simp] theorem permCast_symm {m₁ m₂ : ℕ} (h : m₁ = m₂) (σ : Equiv.Perm (Fin m₁)) :
    (permCast h σ).symm = permCast h σ.symm := rfl
@[simp] theorem permCast_one {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    permCast h (1 : Equiv.Perm (Fin m₁)) = 1 := by ext i; simp [Equiv.Perm.one_def]
@[simp] theorem permCast_self {m : ℕ} (h : m = m) (σ : Equiv.Perm (Fin m)) :
    permCast h σ = σ := by ext i; simp
theorem permCast_rfl {m : ℕ} (σ : Equiv.Perm (Fin m)) : permCast rfl σ = σ :=
  permCast_self rfl σ
@[simp] theorem permCast_trans {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃)
    (σ : Equiv.Perm (Fin m₁)) : permCast h₂ (permCast h₁ σ) = permCast (h₁.trans h₂) σ := by
  subst h₁ h₂; simp
@[simp] theorem permCast_mul {m₁ m₂ : ℕ} (h : m₁ = m₂) (σ₁ σ₂ : Equiv.Perm (Fin m₁)) :
    permCast h (σ₁ * σ₂) = permCast h σ₁ * permCast h σ₂ := by subst h; simp

/-- Permuted size vector `d^σ` satisfying `(shuffleSize d σ)[i] = d[σ.symm i]`. -/
def shuffleSize (d : List ℕ) (σ : Equiv.Perm (Fin d.length)) : List ℕ :=
  List.ofFn fun i : Fin d.length ↦ d[(σ.symm i).1]

@[simp] theorem shuffleSize_length (d : List ℕ) (σ : Equiv.Perm (Fin d.length)) :
    (shuffleSize d σ).length = d.length := List.length_ofFn
@[simp] theorem shuffleSize_getElem (d : List ℕ) (σ : Equiv.Perm (Fin d.length))
    (i : ℕ) (hi : i < (shuffleSize d σ).length) :
    (shuffleSize d σ)[i] = d[(σ.symm ⟨i, (shuffleSize_length d σ) ▸ hi⟩).1] := by
  simp [shuffleSize]
@[simp] theorem shuffleSize_one (d : List ℕ) :
    shuffleSize d (1 : Equiv.Perm (Fin d.length)) = d := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_; simp [shuffleSize, Equiv.Perm.one_def]

@[simp] theorem shuffleSize_shuffle (d : List ℕ) (σ₁ : Equiv.Perm (Fin d.length))
    (σ₂ : Equiv.Perm (Fin (shuffleSize d σ₁).length)) :
    shuffleSize (shuffleSize d σ₁) σ₂ =
      shuffleSize d (permCast (shuffleSize_length d σ₁) σ₂ * σ₁) := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  rw [shuffleSize_getElem, shuffleSize_getElem, shuffleSize_getElem]
  congr 1

@[simp] theorem mem_shuffleSize_iff {d : List ℕ} {σ : Equiv.Perm (Fin d.length)} {x : ℕ} :
    x ∈ shuffleSize d σ ↔ x ∈ d := by
  simp only [shuffleSize, List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨_, (σ.symm ⟨i, by simpa using hi⟩).2, by simpa using h⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨(σ ⟨i, hi⟩).1, by simp, by simp [h]⟩⟩

theorem shuffleSize_eq_of {d d' : List ℕ} {σ : Equiv.Perm (Fin d.length)}
    (hlen : d.length = d'.length)
    (hget : ∀ i : Fin d.length, d[i.1] = d'[(Fin.cast hlen (σ i)).1]) :
    shuffleSize d σ = d' := by
  refine List.ext_getElem (by simpa using hlen) fun i hi₁ _ ↦ ?_
  rw [shuffleSize_getElem]
  simpa using hget (σ.symm ⟨i, by simpa using hi₁⟩)

namespace TensorIdx

theorem cast_getElem {d₁ d₂ : List ℕ} (h : d₁ = d₂) (α : TensorIdx d₁)
    (i : ℕ) (hi : i < d₂.length) :
    (cast h α).1[i]'(by rw [length_val]; exact hi) =
      α.1[i]'(by rw [length_val, h]; exact hi) := by subst h; rfl

/-- Index shuffling equivalence `TensorIdx d ≃ TensorIdx (shuffleSize d σ)`. -/
def shuffle {d : List ℕ} (σ : Equiv.Perm (Fin d.length)) :
    TensorIdx d ≃ TensorIdx (shuffleSize d σ) where
  toFun α :=
    ⟨List.ofFn fun i : Fin d.length ↦ α.1[(σ.symm i).1]'(by rw [α.length_val]; exact (σ.symm i).2),
      forall₂_lt_of_getElem (by simp) fun i _ _ ↦ by
        simp only [List.getElem_ofFn, shuffleSize_getElem]; exact forall₂_lt_getElem α.2 _ _⟩
  invFun β :=
    ⟨List.ofFn fun i : Fin d.length ↦
        β.1[(σ i).1]'(by rw [β.length_val, shuffleSize_length]; exact (σ i).2),
      forall₂_lt_of_getElem (by simp) fun i _ hi₂ ↦ by
        simp only [List.getElem_ofFn]
        have hlt := forall₂_lt_getElem β.2
          (by rw [β.length_val, shuffleSize_length]; exact (σ ⟨i, hi₂⟩).2)
          (by rw [shuffleSize_length]; exact (σ ⟨i, hi₂⟩).2)
        rw [shuffleSize_getElem] at hlt
        simpa using hlt⟩
  left_inv α := ext_getElem fun r ↦ by
    simp [List.getElem_ofFn]
  right_inv β := ext_getElem fun r ↦ by
    simp [List.getElem_ofFn]

theorem shuffle_apply_getElem {d : List ℕ} (σ : Equiv.Perm (Fin d.length))
    (α : TensorIdx d) (i : ℕ) (hi : i < (shuffleSize d σ).length) :
    (shuffle σ α).1[i]'((length_val _).symm ▸ hi) =
      α.1[(σ.symm ⟨i, (shuffleSize_length d σ) ▸ hi⟩).1]'(by
        rw [length_val]; exact (σ.symm _).2) := by
  dsimp only [shuffle, Equiv.coe_fn_mk]; exact List.getElem_ofFn _

@[simp] theorem shuffle_symm_getElem {d : List ℕ} (σ : Equiv.Perm (Fin d.length))
    (β : TensorIdx (shuffleSize d σ)) (i : ℕ) (hi : i < d.length) :
    ((shuffle σ).symm β).1[i]'((length_val _).symm ▸ hi) =
      β.1[(σ ⟨i, hi⟩).1]'(by rw [length_val, shuffleSize_length]; exact (σ ⟨i, hi⟩).2) := by
  dsimp only [shuffle, Equiv.symm, Equiv.coe_fn_mk]; exact List.getElem_ofFn _

@[simp] theorem shuffle_one {d : List ℕ} (α : TensorIdx d) :
    shuffle (1 : Equiv.Perm (Fin d.length)) α = cast (shuffleSize_one d).symm α := by
  refine ext_getElem fun r ↦ ?_
  have hr : r.1 < (shuffleSize d 1).length := r.2
  rw [shuffle_apply_getElem 1 α r.1 hr, cast_getElem (hi := r.2)]; simp [Equiv.Perm.one_def]

@[simp] theorem shuffle_symm_one {d : List ℕ} (β : TensorIdx (shuffleSize d 1)) :
    (shuffle (1 : Equiv.Perm (Fin d.length))).symm β = cast (shuffleSize_one d) β := by
  rw [Equiv.symm_apply_eq]; simp

theorem shuffle_eq_cast {d d' : List ℕ} {σ : Equiv.Perm (Fin d.length)}
    (h : shuffleSize d σ = d') (γ : TensorIdx d) (γ' : TensorIdx d')
    (hget : ∀ i : Fin d.length,
      γ.1[i.1]'(by rw [γ.length_val]; exact i.2) =
        γ'.1[(Fin.cast ((shuffleSize_length d σ).symm.trans (congrArg List.length h))
          (σ i)).1]'(by rw [γ'.length_val]; exact (Fin.cast _ (σ i)).2)) :
    shuffle σ γ = cast h.symm γ' := by
  refine ext_getElem fun r ↦ ?_
  have hr : r.1 < d.length := (shuffleSize_length d σ) ▸ r.2
  rw [shuffle_apply_getElem σ γ r.1 r.2, cast_getElem (hi := r.2)]
  simpa using hget (σ.symm ⟨r.1, hr⟩)

theorem shuffle_symm_cast {d d' : List ℕ} {σ : Equiv.Perm (Fin d.length)}
    (h : shuffleSize d σ = d') (γ : TensorIdx d) (γ' : TensorIdx d')
    (hget : ∀ i : Fin d.length,
      γ.1[i.1]'(by rw [γ.length_val]; exact i.2) =
        γ'.1[(Fin.cast ((shuffleSize_length d σ).symm.trans (congrArg List.length h))
          (σ i)).1]'(by rw [γ'.length_val]; exact (Fin.cast _ (σ i)).2)) :
    (shuffle σ).symm (cast h.symm γ') = γ :=
  (Equiv.symm_apply_eq _).mpr (shuffle_eq_cast h γ γ' hget).symm

/-- Shuffling commutes with Boolean multi-index mixing `TensorIdx.mix`. -/
theorem shuffle_mix {d : List ℕ} (σ : Equiv.Perm (Fin d.length))
    (i : Fin d.length → Bool) (α₀ α₁ : TensorIdx d) :
    shuffle σ (mix i α₀ α₁) =
      mix (fun r ↦ i (σ.symm (Fin.cast (shuffleSize_length d σ) r)))
        (shuffle σ α₀) (shuffle σ α₁) := by
  refine ext_getElem fun r ↦ ?_
  have hr : r.1 < d.length := (shuffleSize_length d σ) ▸ r.2
  have hcast : (⟨r.1, hr⟩ : Fin d.length) = Fin.cast (shuffleSize_length d σ) r := rfl
  rw [shuffle_apply_getElem σ (mix i α₀ α₁) r.1 r.2,
    getElem_mix (α₀ := α₀) (α₁ := α₁) i (σ.symm ⟨r.1, hr⟩),
    getElem_mix (α₀ := shuffle σ α₀) (α₁ := shuffle σ α₁) _ r, hcast]
  cases hi : i (σ.symm (Fin.cast (shuffleSize_length d σ) r))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (shuffle_apply_getElem σ α₀ r.1 r.2).symm
  · simp only [↓reduceIte]
    exact (shuffle_apply_getElem σ α₁ r.1 r.2).symm

end TensorIdx

namespace TensorSpace

/-- Isometric linear equivalence induced by index shuffling on `TensorSpace d`. -/
def shuffle {d : List ℕ} (σ : Equiv.Perm (Fin d.length)) :
    TensorSpace d ≃ₗᵢ[ℂ] TensorSpace (shuffleSize d σ) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (TensorIdx.shuffle σ)

@[simp] theorem shuffle_apply {d : List ℕ} (σ : Equiv.Perm (Fin d.length))
    (T : TensorSpace d) (β : TensorIdx (shuffleSize d σ)) :
    shuffle σ T β = T ((TensorIdx.shuffle σ).symm β) := rfl
theorem shuffle_apply_shuffle {d : List ℕ} (σ : Equiv.Perm (Fin d.length))
    (T : TensorSpace d) (α : TensorIdx d) : shuffle σ T (TensorIdx.shuffle σ α) = T α := by simp
@[simp] theorem shuffle_symm_apply {d : List ℕ} (σ : Equiv.Perm (Fin d.length))
    (T : TensorSpace (shuffleSize d σ)) (α : TensorIdx d) :
    (shuffle σ).symm T α = T (TensorIdx.shuffle σ α) := by
  rw [shuffle, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl
theorem shuffle_norm {d : List ℕ} (σ : Equiv.Perm (Fin d.length)) (T : TensorSpace d) :
    ‖shuffle σ T‖ = ‖T‖ := (shuffle σ).norm_map T
@[simp] theorem shuffle_conj {d : List ℕ} (σ : Equiv.Perm (Fin d.length)) (T : TensorSpace d) :
    (shuffle σ T).conj = shuffle σ T.conj := by ext β; simp

end TensorSpace

namespace NatFreqTensor

/-- Additive equivalence induced by index shuffling on `NatFreqTensor d`. -/
def shuffle {d : List ℕ} (σ : Equiv.Perm (Fin d.length)) :
    NatFreqTensor d ≃+ NatFreqTensor (shuffleSize d σ) where
  toFun A :=
    { toMatrix := Matrix.of fun α β ↦
        A.toMatrix ((TensorIdx.shuffle σ).symm α) ((TensorIdx.shuffle σ).symm β)
      skewHermitian := by
        ext α β; simpa [Matrix.conjTranspose_apply] using
          A.skewHermitian_apply ((TensorIdx.shuffle σ).symm α) ((TensorIdx.shuffle σ).symm β) }
  invFun B :=
    { toMatrix := Matrix.of fun α β ↦ B.toMatrix (TensorIdx.shuffle σ α) (TensorIdx.shuffle σ β)
      skewHermitian := by
        ext α β; simpa [Matrix.conjTranspose_apply] using
          B.skewHermitian_apply (TensorIdx.shuffle σ α) (TensorIdx.shuffle σ β) }
  left_inv A := by ext α β; simp
  right_inv B := by ext α β; simp
  map_add' _ _ := by ext α β; rfl

@[simp] theorem shuffle_toMatrix {d : List ℕ} (σ : Equiv.Perm (Fin d.length))
    (A : NatFreqTensor d) (α β : TensorIdx (shuffleSize d σ)) :
    (shuffle σ A).toMatrix α β =
      A.toMatrix ((TensorIdx.shuffle σ).symm α) ((TensorIdx.shuffle σ).symm β) := rfl

/-- Shuffling intertwines `NatFreqTensor.apply` and `TensorSpace.shuffle`. -/
theorem shuffle_apply {d : List ℕ} (σ : Equiv.Perm (Fin d.length))
    (A : NatFreqTensor d) (T : TensorSpace d) :
    (shuffle σ A).apply (TensorSpace.shuffle σ T) = TensorSpace.shuffle σ (A.apply T) := by
  ext α; simp only [apply_apply, shuffle_toMatrix, TensorSpace.shuffle_apply]
  exact Fintype.sum_equiv (TensorIdx.shuffle σ).symm _ _ fun _ ↦ rfl

end NatFreqTensor

namespace CouplingTensor

/-- Index shuffling equivalence `CouplingTensor m ≃ CouplingTensor m`. -/
def shuffle {m : ℕ} (σ : Equiv.Perm (Fin m)) : CouplingTensor m ≃ CouplingTensor m where
  toFun K i := K (fun r ↦ i (σ r))
  invFun K i := K (fun r ↦ i (σ.symm r))
  left_inv K := by ext i; simp
  right_inv K := by ext i; simp

@[simp] theorem shuffle_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (K : CouplingTensor m)
    (i : Fin m → Bool) : shuffle σ K i = K (fun r ↦ i (σ r)) := rfl
@[simp] theorem shuffle_one {m : ℕ} (K : CouplingTensor m) :
    shuffle (1 : Equiv.Perm (Fin m)) K = K := rfl
@[simp] theorem shuffle_shuffle {m : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin m)) (K : CouplingTensor m) :
    shuffle σ₂ (shuffle σ₁ K) = shuffle (σ₂ * σ₁) K := by ext i; simp [Equiv.Perm.mul_def]
@[simp] theorem shuffle_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    shuffle σ (0 : CouplingTensor m) = 0 := rfl

end CouplingTensor

namespace CharSymbol

/-- Induced index-shuffling action `C^σ` on a characteristic symbol `C : CharSymbol N`. -/
def shuffle {N : ℕ} (C : CharSymbol N) (σ : Equiv.Perm (Fin C.rank)) : CharSymbol N where
  size := shuffleSize C.size (permCast C.rank_def σ)
  coupling :=
    CouplingTensor.cast (shuffleSize_length C.size (permCast C.rank_def σ)).symm
      (CouplingTensor.shuffle (permCast C.rank_def σ) C.coupling)
  freq j := NatFreqTensor.shuffle (permCast C.rank_def σ) (C.freq j)
  init j := TensorSpace.shuffle (permCast C.rank_def σ) (C.init j)
  init_norm j := ((TensorSpace.shuffle (permCast C.rank_def σ)).norm_map (C.init j)).trans
    (C.init_norm j)

@[simp] theorem shuffle_size {N : ℕ} (C : CharSymbol N) (σ : Equiv.Perm (Fin C.rank)) :
    (C.shuffle σ).size = shuffleSize C.size (permCast C.rank_def σ) := rfl
@[simp] theorem shuffle_rank {N : ℕ} (C : CharSymbol N) (σ : Equiv.Perm (Fin C.rank)) :
    (C.shuffle σ).rank = C.rank := shuffleSize_length C.size (permCast C.rank_def σ)
@[simp] theorem shuffle_freq {N : ℕ} (C : CharSymbol N) (σ : Equiv.Perm (Fin C.rank)) (j : Fin N) :
    (C.shuffle σ).freq j = NatFreqTensor.shuffle (permCast C.rank_def σ) (C.freq j) := rfl
@[simp] theorem shuffle_init {N : ℕ} (C : CharSymbol N) (σ : Equiv.Perm (Fin C.rank)) (j : Fin N) :
    (C.shuffle σ).init j = TensorSpace.shuffle (permCast C.rank_def σ) (C.init j) := rfl
@[simp] theorem shuffle_coupling {N : ℕ} (C : CharSymbol N) (σ : Equiv.Perm (Fin C.rank)) :
    (C.shuffle σ).coupling =
      CouplingTensor.cast (shuffleSize_length C.size (permCast C.rank_def σ)).symm
        (CouplingTensor.shuffle (permCast C.rank_def σ) C.coupling) := rfl

theorem eq_cast_of_eq {N : ℕ} {C₁ C₂ : CharSymbol N} (h : C₁ = C₂) :
    (∀ j, TensorSpace.cast (congrArg CharSymbol.size h) (C₁.init j) = C₂.init j) ∧
      (∀ j, NatFreqTensor.cast (congrArg CharSymbol.size h) (C₁.freq j) = C₂.freq j) ∧
      CouplingTensor.cast (congrArg List.length (congrArg CharSymbol.size h)) C₁.coupling =
        C₂.coupling := by subst h; simp

private lemma charSymbol_mk_eq {N : ℕ} {s : List ℕ}
    {K₁ K₂ : CouplingTensor s.length} {A₁ A₂ : Fin N → NatFreqTensor s}
    {T₁ T₂ : Fin N → TensorSpace s} {h₁ : ∀ j, ‖T₁ j‖ = 1} {h₂ : ∀ j, ‖T₂ j‖ = 1}
    (hK : K₁ = K₂) (hA : A₁ = A₂) (hT : T₁ = T₂) :
    (⟨s, K₁, A₁, T₁, h₁⟩ : CharSymbol N) = ⟨s, K₂, A₂, T₂, h₂⟩ := by
  subst hK hA hT; rfl

theorem ext_shuffle {N : ℕ} {C D : CharSymbol N} {σ : Equiv.Perm (Fin C.rank)}
    (σ' : Equiv.Perm (Fin C.size.length)) (hσ : permCast C.rank_def σ = σ')
    (hsize : shuffleSize C.size σ' = D.size)
    (hc : ∀ i : Fin D.size.length → Bool,
      C.coupling (fun a ↦ i (Fin.cast ((shuffleSize_length C.size σ').symm.trans
        (congrArg List.length hsize)) (σ' a))) = D.coupling i)
    (hf : ∀ j (α β : TensorIdx D.size),
      (C.freq j).toMatrix ((TensorIdx.shuffle σ').symm (TensorIdx.cast hsize.symm α))
        ((TensorIdx.shuffle σ').symm (TensorIdx.cast hsize.symm β)) = (D.freq j).toMatrix α β)
    (hi : ∀ j (α : TensorIdx D.size),
      C.init j ((TensorIdx.shuffle σ').symm (TensorIdx.cast hsize.symm α)) = D.init j α) :
    C.shuffle σ = D := by
  subst hσ
  rcases D with ⟨d', K', A', T', hT'⟩
  dsimp only at hsize; subst hsize
  dsimp only [CharSymbol.shuffle]
  refine charSymbol_mk_eq ?_ (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · ext i; rw [CouplingTensor.cast_apply, CouplingTensor.shuffle_apply]
    simpa [Fin.cast_cast] using hc i
  · ext α β; rw [NatFreqTensor.shuffle_toMatrix]
    simpa [TensorIdx.cast_rfl] using hf j α β
  · ext α; rw [TensorSpace.shuffle_apply]
    simpa [TensorIdx.cast_rfl] using hi j α

theorem coupling_of_shuffle_eq {N : ℕ} {C D : CharSymbol N} {σ : Equiv.Perm (Fin C.rank)}
    (σ' : Equiv.Perm (Fin C.size.length)) (hσ : permCast C.rank_def σ = σ')
    (h : C.shuffle σ = D) (hsize : shuffleSize C.size σ' = D.size)
    (i : Fin D.size.length → Bool) :
    C.coupling (fun a ↦ i (Fin.cast ((shuffleSize_length C.size σ').symm.trans
      (congrArg List.length hsize)) (σ' a))) = D.coupling i := by
  subst hσ; subst h; rfl

theorem freq_of_shuffle_eq {N : ℕ} {C D : CharSymbol N} {σ : Equiv.Perm (Fin C.rank)}
    (σ' : Equiv.Perm (Fin C.size.length)) (hσ : permCast C.rank_def σ = σ')
    (h : C.shuffle σ = D) (hsize : shuffleSize C.size σ' = D.size)
    (j : Fin N) (α β : TensorIdx D.size) :
    (C.freq j).toMatrix ((TensorIdx.shuffle σ').symm (TensorIdx.cast hsize.symm α))
      ((TensorIdx.shuffle σ').symm (TensorIdx.cast hsize.symm β)) = (D.freq j).toMatrix α β := by
  subst hσ; subst h; rfl

theorem init_of_shuffle_eq {N : ℕ} {C D : CharSymbol N} {σ : Equiv.Perm (Fin C.rank)}
    (σ' : Equiv.Perm (Fin C.size.length)) (hσ : permCast C.rank_def σ = σ')
    (h : C.shuffle σ = D) (hsize : shuffleSize C.size σ' = D.size)
    (j : Fin N) (α : TensorIdx D.size) :
    C.init j ((TensorIdx.shuffle σ').symm (TensorIdx.cast hsize.symm α)) = D.init j α := by
  subst hσ; subst h; rfl

@[simp] theorem shuffle_one {N : ℕ} (C : CharSymbol N) :
    C.shuffle (1 : Equiv.Perm (Fin C.rank)) = C := by
  refine ext_shuffle 1 (permCast_one _) (shuffleSize_one _) (fun _ ↦ rfl)
    (fun _ _ _ ↦ ?_) (fun _ _ ↦ ?_) <;> simp

theorem shuffle_shuffle {N : ℕ} (C : CharSymbol N) (σ₁ : Equiv.Perm (Fin C.rank))
    (σ₂ : Equiv.Perm (Fin (C.shuffle σ₁).rank)) :
    (C.shuffle σ₁).shuffle σ₂ = C.shuffle (permCast (shuffle_rank C σ₁) σ₂ * σ₁) := by
  let σ₁' := permCast C.rank_def σ₁
  let σ₂' := permCast (C.shuffle σ₁).rank_def σ₂
  let σ₂'' : Equiv.Perm (Fin (shuffleSize C.size σ₁').length) :=
    permCast (congrArg List.length (shuffle_size C σ₁)) σ₂'
  have hσ_eq : permCast C.rank_def (permCast (shuffle_rank C σ₁) σ₂ * σ₁) =
      permCast (shuffleSize_length C.size σ₁') σ₂'' * σ₁' := by
    ext a
    simp only [permCast_apply, Equiv.Perm.mul_apply, Fin.val_cast, σ₁', σ₂', σ₂'']
    rfl
  have hsz1 : shuffleSize (C.shuffle σ₁).size σ₂' = shuffleSize (shuffleSize C.size σ₁') σ₂'' := by
    have hlen : (shuffleSize (C.shuffle σ₁).size σ₂').length =
        (shuffleSize (shuffleSize C.size σ₁') σ₂'').length := by
      rw [shuffleSize_length, shuffleSize_length, shuffleSize_length]
      exact CharSymbol.shuffle_rank C σ₁
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
    rw [shuffleSize_getElem, shuffleSize_getElem]
    have hidx_eq :
        (σ₂'.symm ⟨i, shuffleSize_length (C.shuffle σ₁).size σ₂' ▸ hi₁⟩).1 =
        (σ₂''.symm ⟨i, shuffleSize_length (shuffleSize C.size σ₁') σ₂'' ▸ hi₂⟩).1 := by
      let i₁ : Fin (C.shuffle σ₁).size.length :=
        ⟨i, shuffleSize_length (C.shuffle σ₁).size σ₂' ▸ hi₁⟩
      let i₂ : Fin (shuffleSize C.size σ₁').length :=
        ⟨i, shuffleSize_length (shuffleSize C.size σ₁') σ₂'' ▸ hi₂⟩
      change (σ₂'.symm i₁).1 = (σ₂''.symm i₂).1
      dsimp only [σ₂'']
      rw [permCast_symm, permCast_apply, Fin.val_cast]
      exact congrArg (fun x ↦ (σ₂'.symm x).1) (Fin.ext rfl)
    have hget : ∀ k₁ k₂ : ℕ, k₁ = k₂ → (hk₁ : k₁ < (C.shuffle σ₁).size.length) →
        (hk₂ : k₂ < (shuffleSize C.size σ₁').length) →
        (C.shuffle σ₁).size[k₁]'hk₁ = (shuffleSize C.size σ₁')[k₂]'hk₂ := by
      rintro k₁ k₂ rfl hk₁ hk₂; rfl
    exact hget _ _ hidx_eq _ _
  have hsize : shuffleSize (C.shuffle σ₁).size σ₂' =
      (C.shuffle (permCast (shuffle_rank C σ₁) σ₂ * σ₁)).size := by
    rw [hsz1, shuffleSize_shuffle, ← hσ_eq]; rfl
  have hidx : ∀ γ : TensorIdx (C.shuffle (permCast (shuffle_rank C σ₁) σ₂ * σ₁)).size,
      (TensorIdx.shuffle σ₁').symm (TensorIdx.cast (shuffle_size C σ₁)
        ((TensorIdx.shuffle σ₂').symm (TensorIdx.cast hsize.symm γ))) =
      (TensorIdx.shuffle (permCast C.rank_def
        (permCast (shuffle_rank C σ₁) σ₂ * σ₁))).symm (TensorIdx.cast (shuffle_size C _) γ) := by
    intro γ; apply TensorIdx.ext_getElem; intro r
    have hr₁ : (σ₁' r).1 < (C.shuffle σ₁).size.length := by
      rw [shuffle_size, shuffleSize_length]; exact (σ₁' r).2
    have hr₂' : (σ₂' ⟨(σ₁' r).1, hr₁⟩).1 < (shuffleSize (C.shuffle σ₁).size σ₂').length := by
      rw [shuffleSize_length]; exact (σ₂' _).2
    have hrR : (permCast C.rank_def (permCast (shuffle_rank C σ₁) σ₂ * σ₁) r).1 <
        (C.shuffle (permCast (shuffle_rank C σ₁) σ₂ * σ₁)).size.length := by
      rw [shuffle_size, shuffleSize_length]; exact (permCast _ _ r).2
    have hL1 := TensorIdx.shuffle_symm_getElem σ₁' (TensorIdx.cast (shuffle_size C σ₁)
        ((TensorIdx.shuffle σ₂').symm (TensorIdx.cast hsize.symm γ))) r.1 r.2
    have hL2 := TensorIdx.cast_getElem (shuffle_size C σ₁)
        ((TensorIdx.shuffle σ₂').symm (TensorIdx.cast hsize.symm γ)) (σ₁' r).1 hr₁
    have hL3 := TensorIdx.shuffle_symm_getElem σ₂' (TensorIdx.cast hsize.symm γ) (σ₁' r).1 hr₁
    have hL4 := TensorIdx.cast_getElem hsize.symm γ (σ₂' ⟨(σ₁' r).1, hr₁⟩).1 hr₂'
    have hR1 := TensorIdx.shuffle_symm_getElem
        (permCast C.rank_def (permCast (shuffle_rank C σ₁) σ₂ * σ₁))
        (TensorIdx.cast (shuffle_size C _) γ) r.1 r.2
    have hR2 := TensorIdx.cast_getElem (shuffle_size C _) γ _ hrR
    have hval : (σ₂' ⟨(σ₁' r).1, hr₁⟩).1 =
        (permCast C.rank_def (permCast (shuffle_rank C σ₁) σ₂ * σ₁) r).1 := by
      have hr := congrArg (fun p : Equiv.Perm (Fin C.size.length) ↦ (p r).1) hσ_eq
      simp only [permCast_apply, Equiv.Perm.mul_apply, Fin.val_cast, σ₁', σ₂', σ₂''] at hr ⊢
      exact hr.symm
    have hmid :
        γ.1[(σ₂' ⟨(σ₁' r).1, hr₁⟩).1]'(by rw [γ.length_val, ← hsize]; exact hr₂') =
        γ.1[(permCast C.rank_def (permCast (shuffle_rank C σ₁) σ₂ * σ₁) r).1]'(by
          rw [γ.length_val]; exact hrR) :=
      congrArg (fun k : Fin γ.1.length ↦ γ.1[k.1]'k.2)
        (Fin.ext (a := ⟨(σ₂' ⟨(σ₁' r).1, hr₁⟩).1, by rw [γ.length_val, ← hsize]; exact hr₂'⟩)
          (b := ⟨(permCast C.rank_def (permCast (shuffle_rank C σ₁) σ₂ * σ₁) r).1,
            by rw [γ.length_val]; exact hrR⟩) hval)
    exact hL1.trans (hL2.trans (hL3.trans (hL4.trans (hmid.trans (hR1.trans hR2).symm))))
  refine ext_shuffle σ₂' rfl hsize (fun i ↦ ?_) (fun j α β ↦ ?_) (fun j α ↦ ?_)
  · have hL : (C.shuffle σ₁).coupling (fun a ↦ i (Fin.cast ((shuffleSize_length _ σ₂').symm.trans
        (congrArg List.length hsize)) (σ₂' a))) =
      C.coupling (fun a ↦ i (Fin.cast ((shuffleSize_length _ σ₂').symm.trans
        (congrArg List.length hsize)) (σ₂' (Fin.cast (shuffleSize_length _ σ₁').symm (σ₁' a))))) :=
      rfl
    have hR : (C.shuffle (permCast (shuffle_rank C σ₁) σ₂ * σ₁)).coupling i =
      C.coupling (fun a ↦ i (Fin.cast ((shuffleSize_length _ _).symm.trans
        (congrArg List.length (shuffle_size C _)))
        (permCast C.rank_def (permCast (shuffle_rank C σ₁) σ₂ * σ₁) a))) := rfl
    rw [hL, hR]
    refine congrArg C.coupling (funext fun a ↦ congrArg i (Fin.ext ?_))
    have ha := congrArg (fun p : Equiv.Perm (Fin C.size.length) ↦ (p a).1) hσ_eq
    simp only [permCast_apply, Equiv.Perm.mul_apply, Fin.val_cast, σ₁', σ₂', σ₂''] at ha ⊢
    exact ha.symm
  · have hLHS : ((C.shuffle σ₁).freq j).toMatrix
        ((TensorIdx.shuffle σ₂').symm (TensorIdx.cast hsize.symm α))
        ((TensorIdx.shuffle σ₂').symm (TensorIdx.cast hsize.symm β)) =
        (C.freq j).toMatrix
          ((TensorIdx.shuffle σ₁').symm (TensorIdx.cast (shuffle_size C σ₁)
            ((TensorIdx.shuffle σ₂').symm (TensorIdx.cast hsize.symm α))))
          ((TensorIdx.shuffle σ₁').symm (TensorIdx.cast (shuffle_size C σ₁)
            ((TensorIdx.shuffle σ₂').symm (TensorIdx.cast hsize.symm β)))) := rfl
    have hRHS : ((C.shuffle (permCast (shuffle_rank C σ₁) σ₂ * σ₁)).freq j).toMatrix α β =
        (C.freq j).toMatrix
          ((TensorIdx.shuffle (permCast C.rank_def
            (permCast (shuffle_rank C σ₁) σ₂ * σ₁))).symm (TensorIdx.cast (shuffle_size C _) α))
          ((TensorIdx.shuffle (permCast C.rank_def
            (permCast (shuffle_rank C σ₁) σ₂ * σ₁))).symm (TensorIdx.cast (shuffle_size C _) β)) :=
      rfl
    rw [hLHS, hRHS, hidx α, hidx β]
  · have hLHS : ((C.shuffle σ₁).init j)
        ((TensorIdx.shuffle σ₂').symm (TensorIdx.cast hsize.symm α)) =
        (C.init j) ((TensorIdx.shuffle σ₁').symm (TensorIdx.cast (shuffle_size C σ₁)
          ((TensorIdx.shuffle σ₂').symm (TensorIdx.cast hsize.symm α)))) := rfl
    have hRHS : ((C.shuffle (permCast (shuffle_rank C σ₁) σ₂ * σ₁)).init j) α =
        (C.init j) ((TensorIdx.shuffle (permCast C.rank_def
          (permCast (shuffle_rank C σ₁) σ₂ * σ₁))).symm (TensorIdx.cast (shuffle_size C _) α)) :=
      rfl
    rw [hLHS, hRHS, hidx α]

theorem shuffle_isNormalized {N : ℕ} {C : CharSymbol N} (hC : C.IsNormalized)
    (σ : Equiv.Perm (Fin C.rank)) : (C.shuffle σ).IsNormalized := fun d hd ↦
  hC d ((mem_shuffleSize_iff).mp ((shuffle_size C σ) ▸ hd))

end CharSymbol

/-! ### 2. Covariance Lemma and Symmetry Corollary (Section 5.5) -/

/-- Shuffling equivalence on binary polarity selectors `Fin d.length → Bool`. -/
def shuffleBool {d : List ℕ} (σ : Equiv.Perm (Fin d.length)) :
    (Fin d.length → Bool) ≃ (Fin (shuffleSize d σ).length → Bool) where
  toFun i r := i (σ.symm (Fin.cast (shuffleSize_length d σ) r))
  invFun i' r := i' (Fin.cast (shuffleSize_length d σ).symm (σ r))
  left_inv i := by ext r; simp
  right_inv i' := by ext r; simp

theorem loheTensorCouplingTerm_shuffle {d : List ℕ} (σ : Equiv.Perm (Fin d.length))
    (i : Fin d.length → Bool) (T S : TensorSpace d) :
    loheTensorCouplingTerm (shuffleBool σ i) (TensorSpace.shuffle σ T)
        (TensorSpace.shuffle σ S) =
      TensorSpace.shuffle σ (loheTensorCouplingTerm i T S) := by
  ext β; obtain ⟨α₀, rfl⟩ := (TensorIdx.shuffle σ).surjective β
  simp only [loheTensorCouplingTerm_apply, TensorSpace.shuffle_apply_shuffle]
  refine Fintype.sum_equiv (TensorIdx.shuffle σ).symm _ _ fun α₁' ↦ ?_
  obtain ⟨α₁, rfl⟩ := (TensorIdx.shuffle σ).surjective α₁'
  simp only [shuffleBool, Equiv.coe_fn_mk]
  rw [Equiv.symm_apply_apply, ← TensorIdx.shuffle_mix σ i α₀ α₁,
    ← TensorIdx.shuffle_mix σ (fun r ↦ !(i r)) α₀ α₁]
  simp only [TensorSpace.shuffle_apply_shuffle]

theorem loheTensorRHS_shuffle {N : ℕ} {d : List ℕ} (σ : Equiv.Perm (Fin d.length))
    (K : CouplingTensor d.length) (A : Fin N → NatFreqTensor d)
    (T : Fin N → TensorSpace d) (j : Fin N) :
    loheTensorRHS
        (CouplingTensor.cast (shuffleSize_length d σ).symm (CouplingTensor.shuffle σ K))
        (fun k ↦ NatFreqTensor.shuffle σ (A k))
        (fun k ↦ TensorSpace.shuffle σ (T k)) j =
      TensorSpace.shuffle σ (loheTensorRHS K A T j) := by
  ext β; obtain ⟨α, rfl⟩ := (TensorIdx.shuffle σ).surjective β
  simp only [loheTensorRHS_def, PiLp.add_apply, NatFreqTensor.shuffle_apply,
    TensorSpace.shuffle_apply_shuffle, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    Complex.real_smul]
  congr 1; refine (Fintype.sum_equiv (shuffleBool σ) _ _ fun i ↦ ?_).symm
  have hK : CouplingTensor.cast (shuffleSize_length d σ).symm (CouplingTensor.shuffle σ K)
      (shuffleBool σ i) = K i := by
    rw [CouplingTensor.cast_apply, CouplingTensor.shuffle_apply]; congr 1; ext r; simp [shuffleBool]
  simp only [hK, loheTensorCouplingTerm_shuffle, TensorSpace.shuffle_apply_shuffle]

private lemma loheTensorRHS_cast {N : ℕ} {d₁ d₂ : List ℕ} (h : d₁ = d₂)
    (K : CouplingTensor d₁.length) (A : Fin N → NatFreqTensor d₁)
    (T : Fin N → TensorSpace d₁) (j : Fin N) :
    TensorSpace.cast h (loheTensorRHS K A T j) =
      loheTensorRHS (CouplingTensor.cast (congrArg List.length h) K)
        (fun k ↦ NatFreqTensor.cast h (A k)) (fun k ↦ TensorSpace.cast h (T k)) j := by
  subst h; simp

private def shuffleCLM {d : List ℕ} (σ : Equiv.Perm (Fin d.length)) :
    TensorSpace d →L[ℝ] TensorSpace (shuffleSize d σ) :=
  LinearIsometry.toContinuousLinearMap
    { toFun := TensorSpace.shuffle σ, map_add' := map_add (TensorSpace.shuffle σ),
      map_smul' := fun r T ↦ by ext α; simp [Complex.real_smul],
      norm_map' := (TensorSpace.shuffle σ).norm_map }

private def castCLM {d₁ d₂ : List ℕ} (h : d₁ = d₂) : TensorSpace d₁ →L[ℝ] TensorSpace d₂ :=
  LinearIsometry.toContinuousLinearMap
    { toFun := TensorSpace.cast h, map_add' := map_add (TensorSpace.cast h),
      map_smul' := fun r T ↦ by ext α; simp [Complex.real_smul],
      norm_map' := (TensorSpace.cast h).norm_map }

/-- Covariance of global ODE solutions under index shuffling. -/
theorem IsLoheTensorODE.shuffle {N : ℕ} {d : List ℕ} (σ : Equiv.Perm (Fin d.length))
    {K : CouplingTensor d.length} {A : Fin N → NatFreqTensor d}
    {T₀ : Fin N → TensorSpace d} {T : ℝ → Fin N → TensorSpace d}
    (hsol : IsLoheTensorODE K A T₀ T) :
    IsLoheTensorODE
      (CouplingTensor.cast (shuffleSize_length d σ).symm (CouplingTensor.shuffle σ K))
      (fun k ↦ NatFreqTensor.shuffle σ (A k)) (fun k ↦ TensorSpace.shuffle σ (T₀ k))
      (fun t k ↦ TensorSpace.shuffle σ (T t k)) := by
  refine ⟨fun j ↦ by simp [hsol.init j], fun t j ↦ ?_⟩
  have hc := (shuffleCLM σ).hasFDerivAt.comp_hasDerivAt t (hsol.hasDerivAt t j)
  simpa only [Function.comp_def, ContinuousLinearMap.fderiv, shuffleCLM,
    ContinuousLinearMap.coe_mk', LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, loheTensorRHS_shuffle] using hc

/-- Covariance lemma (Section 5.5): if `{T_j}` solves `C`, then `{T_j^σ}` solves `C^σ`. -/
theorem IsLoheTensorSol.shuffle {N : ℕ} {C : CharSymbol N} (σ : Equiv.Perm (Fin C.rank))
    {T : ℝ → Fin N → TensorSpace C.size} (hsol : IsLoheTensorSol C T) :
    IsLoheTensorSol (C.shuffle σ)
      (fun t j ↦ TensorSpace.shuffle (permCast C.rank_def σ) (T t j)) :=
  IsLoheTensorODE.shuffle (permCast C.rank_def σ) hsol

/-- Symmetry corollary (Section 5.5): if `C.shuffle σ = C`, every solution `T` satisfies
`T t j = TensorSpace.cast ... (TensorSpace.shuffle ... (T t j))`. -/
theorem IsLoheTensorSol.eq_shuffle_of_shuffle_eq {N : ℕ} {C : CharSymbol N}
    {σ : Equiv.Perm (Fin C.rank)} (hC : C.shuffle σ = C)
    {T : ℝ → Fin N → TensorSpace C.size} (hsol : IsLoheTensorSol C T) :
    ∀ t j, T t j = TensorSpace.cast (congrArg CharSymbol.size hC)
      (TensorSpace.shuffle (permCast C.rank_def σ) (T t j)) := by
  have hsize : (C.shuffle σ).size = C.size := congrArg CharSymbol.size hC
  let T' : ℝ → Fin N → TensorSpace C.size :=
    fun t j ↦ TensorSpace.cast hsize (TensorSpace.shuffle (permCast C.rank_def σ) (T t j))
  have hsol' : IsLoheTensorSol C T' := by
    have hshuf := hsol.shuffle σ
    obtain ⟨hinit, hfreq, hcoup⟩ := CharSymbol.eq_cast_of_eq hC
    refine ⟨fun j ↦ by simp only [T', hshuf.init j, hinit j], fun t j ↦ ?_⟩
    have hrhs : TensorSpace.cast hsize
        (loheTensorRHS (C.shuffle σ).coupling (C.shuffle σ).freq
          (fun k ↦ TensorSpace.cast (CharSymbol.shuffle_size C σ).symm
            (TensorSpace.shuffle (permCast C.rank_def σ) (T t k))) j) =
        loheTensorRHS C.coupling C.freq (T' t) j := by
      rw [loheTensorRHS_cast, hcoup]; simp only [T', hfreq]; rfl
    have hc := (castCLM hsize).hasFDerivAt.comp_hasDerivAt t (hshuf.hasDerivAt t j)
    refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    change TensorSpace.cast hsize (loheTensorRHS (C.shuffle σ).coupling (C.shuffle σ).freq
      (fun k ↦ TensorSpace.shuffle (permCast C.rank_def σ) (T t k)) j) = _
    exact hrhs
  intro t j
  exact congrFun (congrFun ((existsUnique_loheTensorSol C).unique hsol hsol') t) j

end Papers.arxiv_2112_14272
