module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Brandsen, Isabelle J. Geng, Mark M.
   Wilde, Gilad Gour, "Quantum conditional entropy from information-theoretic principles",
   arXiv:2110.15330 (v1), https://arxiv.org/abs/2110.15330. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_15330.Basic
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness

/-!
# Semi-Causal Channels, Conditional Unitality, and Conditional Majorization

Definitions 1–4 and Lemmas 1–3 of Section III (`main2.tex`
lines 177–343) of Sarah Brandsen, Isabelle J. Geng, Mark M. Wilde, and Gilad Gour, *"Quantum
conditional entropy from information-theoretic principles"*, `arXiv:2110.15330v1`, formalized
under standard Lean axioms. -/

public section
noncomputable section
open scoped ComplexOrder Kronecker Matrix MatrixOrder
universe u

namespace Papers.arxiv_2110_15330
local notation "EndMat " A:max => Matrix A A ℂ
local infixr:26 " ⟶ₘ " => fun A B => Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ

/-! ### Kraus Trace-Preservation and Partial-Trace Channels -/
private abbrev Mat (A B : Type*) := Matrix A B ℂ
private lemma trace_single_eq {A : Type*} [Fintype A] [DecidableEq A] (i j : A) :
    (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
  by_cases hij : i = j <;> simp [hij, Matrix.trace]
private lemma partialTraceLeft_sum_eq {ι A B : Type*} [Fintype A] (s : Finset ι)
    (F : ι → EndMat (A × B)) :
    (∑ r ∈ s, F r).partialTraceLeft = ∑ r ∈ s, (F r).partialTraceLeft := by
  ext; simp only [Matrix.partialTraceLeft_apply, Matrix.sum_apply]; exact Finset.sum_comm
private lemma linearMap_ext_single {S V : Type*} [Finite S] [DecidableEq S] [AddCommMonoid V]
    [Module ℂ V] {L₁ L₂ : EndMat S →ₗ[ℂ] V}
    (h : ∀ i j : S, L₁ (Matrix.single i j 1) = L₂ (Matrix.single i j 1)) (X : EndMat S) :
    L₁ X = L₂ X := by
  have _ := Fintype.ofFinite S; rw [matrix_eq_sum_single X]
  simp only [map_sum, LinearMap.map_smul, h]
private def kroneckerRightLin {A B : Type*} (M : EndMat A) : B ⟶ₘ (A × B) :=
  { toFun Y := M ⊗ₖ Y, map_add' _ _ := by ext; simp [mul_add],
    map_smul' _ _ := by ext; simp [mul_left_comm] }
private def kroneckerLeftLin {A B : Type*} (N : EndMat B) : A ⟶ₘ (A × B) :=
  { toFun X := X ⊗ₖ N, map_add' _ _ := by ext; simp [add_mul],
    map_smul' _ _ := by ext; simp [mul_assoc] }
private lemma partialTraceLeft_single {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (a₁ a₂ : A) (b₁ b₂ : B) : (Matrix.single (a₁, b₁) (a₂, b₂) (1 : ℂ)).partialTraceLeft =
      if a₁ = a₂ then Matrix.single b₁ b₂ 1 else 0 := by
  ext; simp only [Matrix.partialTraceLeft_apply, Matrix.single_apply, Prod.ext_iff]
  by_cases ha : a₁ = a₂
  · subst ha
    rw [Finset.sum_eq_single a₁ (fun _ _ hne ↦ by simp [hne.symm]) (by simp)]
    simp [Matrix.single_apply]
  · simp only [ha, ↓reduceIte, Matrix.zero_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs <;> grind
private lemma isTracePreserving_of_kraus {ι A B : Type*} [Fintype ι] [Fintype A] [DecidableEq A]
    [Fintype B] (K : ι → Mat B A) {Φ : A ⟶ₘ B} (hΦ : ∀ X, Φ X = ∑ s : ι, K s * X * (K s)ᴴ)
    (hsum : ∑ s : ι, (K s)ᴴ * K s = 1) :
    IsTracePreserving Φ := isTracePreserving_iff.mpr fun X ↦ by
  have htr (s : ι) : (K s * X * (K s)ᴴ).trace = ((K s)ᴴ * K s * X).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm (K s), Matrix.mul_assoc, Matrix.trace_mul_comm X]
  rw [hΦ X, Matrix.trace_sum]; simp_rw [htr, ← Matrix.trace_sum, ← Matrix.sum_mul, hsum,
    Matrix.one_mul]
private lemma sum_conjTranspose_mul_self_of_kraus {ι A B : Type*} [Fintype ι] [Fintype A]
    [DecidableEq A] [Fintype B] (K : ι → Mat B A) {Φ : A ⟶ₘ B}
    (hΦ : ∀ X, Φ X = ∑ s : ι, K s * X * (K s)ᴴ) (hTP : IsTracePreserving Φ) :
    ∑ s : ι, (K s)ᴴ * K s = 1 := by
  ext i j; have h := isTracePreserving_iff.mp hTP (Matrix.single j i 1)
  rw [hΦ, trace_single_eq] at h; simp only [eq_comm (a := j)] at h
  rw [Matrix.one_apply, ← h, Matrix.trace_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
    Matrix.conjTranspose_apply, ite_and]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
/-- Left partial trace $\mathrm{Tr}_A : M_{A \times B}(\mathbb{C}) \to M_B(\mathbb{C})$. -/
def partialTraceLeftMap (A B : Type*) [Fintype A] : (A × B) ⟶ₘ B :=
  { toFun := Matrix.partialTraceLeft, map_add' := Matrix.partialTraceLeft_add,
    map_smul' := Matrix.partialTraceLeft_smul }
theorem partialTraceLeftMap_def {A B : Type*} [Fintype A] (X : EndMat (A × B)) :
    partialTraceLeftMap A B X = X.partialTraceLeft := by rfl
@[simp, grind =] theorem partialTraceLeftMap_apply {A B : Type*} [Fintype A] (X : EndMat (A × B)) :
    partialTraceLeftMap A B X = X.partialTraceLeft := by rfl
theorem isQuantumChannel_partialTraceLeftMap (A B : Type*) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] : IsQuantumChannel (partialTraceLeftMap A B) := by
  let K : A → Mat B (A × B) := fun a ↦ Matrix.of fun b p ↦ if p = (a, b) then 1 else 0
  refine isQuantumChannel_iff.mpr ⟨isCPMap_of_kraus K fun X ↦ ?_,
    isTracePreserving_iff.mpr Matrix.trace_partialTraceLeft⟩
  ext b₁ b₂; simp only [partialTraceLeftMap_apply, Matrix.partialTraceLeft_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, b₂) (fun p _ hp ↦ by simp [K, hp]) (by simp),
    Matrix.mul_apply, Finset.sum_eq_single (a, b₁) (fun p _ hp ↦ by simp [K, hp]) (by simp)]
  simp [K]
/-- Right partial trace $\mathrm{Tr}_B : M_{A \times B}(\mathbb{C}) \to M_A(\mathbb{C})$. -/
def partialTraceRightMap (A B : Type*) [Fintype B] : (A × B) ⟶ₘ A :=
  { toFun := Matrix.partialTraceRight, map_add' := Matrix.partialTraceRight_add,
    map_smul' := Matrix.partialTraceRight_smul }
theorem partialTraceRightMap_def {A B : Type*} [Fintype B] (X : EndMat (A × B)) :
    partialTraceRightMap A B X = X.partialTraceRight := by rfl
@[simp, grind =] theorem partialTraceRightMap_apply {A B : Type*} [Fintype B] (X : EndMat (A × B)) :
    partialTraceRightMap A B X = X.partialTraceRight := by rfl
theorem isQuantumChannel_partialTraceRightMap (A B : Type*) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] : IsQuantumChannel (partialTraceRightMap A B) := by
  let K : B → Mat A (A × B) := fun b ↦ Matrix.of fun a p ↦ if p = (a, b) then 1 else 0
  refine isQuantumChannel_iff.mpr ⟨isCPMap_of_kraus K fun X ↦ ?_,
    isTracePreserving_iff.mpr Matrix.trace_partialTraceRight⟩
  ext a₁ a₂
  simp only [partialTraceRightMap_apply, Matrix.partialTraceRight_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (a₂, b) (fun p _ hp ↦ by simp [K, hp]) (by simp),
    Matrix.mul_apply, Finset.sum_eq_single (a₁, b) (fun p _ hp ↦ by simp [K, hp]) (by simp)]
  simp [K]
@[simp] theorem tensorChannel_id_id {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (X : EndMat (A × B)) :
    tensorChannel (LinearMap.id : A ⟶ₘ A) (LinearMap.id : B ⟶ₘ B) X = X := by
  ext ⟨_, _⟩ ⟨_, _⟩; rw [tensorChannel_def]; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
@[simp] theorem maxMixedState_prod (A A' : Type*) [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] : maxMixedState (A × A') = maxMixedState A ⊗ₖ maxMixedState A' := by
  ext ⟨a₁, a'₁⟩ ⟨a₂, a'₂⟩; simp only [maxMixedState_apply, Matrix.kroneckerMap_apply, Prod.ext_iff,
    Fintype.card_prod, Nat.cast_mul, mul_inv_rev]
  by_cases ha : a₁ = a₂ <;> by_cases ha' : a'₁ = a'₂ <;> simp [ha, ha', mul_comm]

/-! ### Definition 1: Semi-Causal Channels and Marginal Channel -/
section SemiCausalDefs
variable {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype A']
/-- A bipartite map $\mathcal{N}_{AB \to A'B'}$ is $A \not\to B'$ semi-causal if every local
channel on `A` leaves the reduced output on `B'` unchanged. -/
def IsSemiCausal [Fintype B] [DecidableEq B] (𝒩 : (A × B) ⟶ₘ (A' × B')) : Prop :=
  ∀ ℳ : A ⟶ₘ A, IsQuantumChannel ℳ → ∀ X : EndMat (A × B),
    (𝒩 (tensorChannel ℳ LinearMap.id X)).partialTraceLeft = (𝒩 X).partialTraceLeft
theorem isSemiCausal_def [Fintype B] [DecidableEq B] (𝒩 : (A × B) ⟶ₘ (A' × B')) :
    IsSemiCausal 𝒩 = (∀ ℳ : A ⟶ₘ A, IsQuantumChannel ℳ → ∀ X : EndMat (A × B),
      (𝒩 (tensorChannel ℳ LinearMap.id X)).partialTraceLeft = (𝒩 X).partialTraceLeft) := by rfl
theorem isSemiCausal_iff [Fintype B] [DecidableEq B] {𝒩 : (A × B) ⟶ₘ (A' × B')} :
    IsSemiCausal 𝒩 ↔ ∀ ℳ : A ⟶ₘ A, IsQuantumChannel ℳ → ∀ X : EndMat (A × B),
      (𝒩 (tensorChannel ℳ LinearMap.id X)).partialTraceLeft = (𝒩 X).partialTraceLeft := by rfl
/-- The reduced channel $Y \mapsto \mathrm{Tr}_{A'}[\mathcal{N}(\mathbf{u}_A \otimes Y)]$. -/
def marginalChannelB (𝒩 : (A × B) ⟶ₘ (A' × B')) : B ⟶ₘ B' :=
  (partialTraceLeftMap A' B').comp (𝒩.comp (kroneckerRightLin (maxMixedState A)))
theorem marginalChannelB_def (𝒩 : (A × B) ⟶ₘ (A' × B')) (Y : EndMat B) :
    marginalChannelB 𝒩 Y = (𝒩 (maxMixedState A ⊗ₖ Y)).partialTraceLeft := by rfl
@[simp, grind =] theorem marginalChannelB_apply (𝒩 : (A × B) ⟶ₘ (A' × B')) (Y : EndMat B) :
    marginalChannelB 𝒩 Y = (𝒩 (maxMixedState A ⊗ₖ Y)).partialTraceLeft := by rfl
private lemma isQuantumChannel_kroneckerRightLin_maxMixedState [Nonempty A] [Fintype B]
    [DecidableEq B] : IsQuantumChannel (kroneckerRightLin (B := B) (maxMixedState A)) := by
  let f : B × (A × B) → A × (B × B) := fun x ↦ (x.2.1, (x.1, x.2.2))
  have hchoi : choiMatrix (kroneckerRightLin (B := B) (maxMixedState A)) =
      (maxMixedState A ⊗ₖ choiMatrix (LinearMap.id : B ⟶ₘ B)).submatrix f f := by
    ext ⟨_, _, _⟩ ⟨_, _, _⟩; simp [kroneckerRightLin, choiMatrix_apply, f]
  refine isQuantumChannel_iff.mpr ⟨isCPMap_iff.mpr (hchoi ▸
    ((posSemidef_maxMixedState A).kronecker (isCPMap_iff.mp IsCPMap.id)).submatrix f),
    isTracePreserving_iff.mpr fun Y ↦ ?_⟩
  change (maxMixedState A ⊗ₖ Y).trace = Y.trace
  rw [← Matrix.trace_partialTraceLeft, Matrix.partialTraceLeft_kronecker, trace_maxMixedState,
    one_smul]
theorem isQuantumChannel_marginalChannelB [Nonempty A] [Fintype B] [DecidableEq B] [Fintype B']
    {𝒩 : (A × B) ⟶ₘ (A' × B')} (h𝒩 : IsQuantumChannel 𝒩) :
    IsQuantumChannel (marginalChannelB 𝒩) := by
  classical
  exact (isQuantumChannel_partialTraceLeftMap A' B').comp
    (h𝒩.comp isQuantumChannel_kroneckerRightLin_maxMixedState)
theorem isSemiCausal_iff_partialTraceLeft_eq_marginalChannelB [Nonempty A] [Fintype B]
    [DecidableEq B] {𝒩 : (A × B) ⟶ₘ (A' × B')} : IsSemiCausal 𝒩 ↔
      ∀ X : EndMat (A × B), (𝒩 X).partialTraceLeft = marginalChannelB 𝒩 X.partialTraceLeft :=
  ⟨fun hsc X ↦ by simpa using (hsc (randomizingChannel A A)
    (isQuantumChannel_randomizingChannel A A) X).symm, fun h _ hℳ _ ↦ by
      rw [h, partialTraceLeft_tensorChannel_of_isTracePreserving hℳ.isTracePreserving,
        LinearMap.id_apply, ← h]⟩
end SemiCausalDefs

/-! ### Lemma 1: Isometric-Channel Factorization of Semi-Causal Channels -/
/-- Reassociates bipartite-tripartite matrices from `A × (R × B')` to `(A × R) × B'`. -/
def assocMatrixEquiv (A R B' : Type*) : EndMat (A × (R × B')) ≃ₗ[ℂ] EndMat ((A × R) × B') :=
  { toFun M := M.submatrix (Equiv.prodAssoc A R B') (Equiv.prodAssoc A R B')
    invFun N := N.submatrix (Equiv.prodAssoc A R B').symm (Equiv.prodAssoc A R B').symm
    map_add' _ _ := rfl, map_smul' _ _ := rfl
    left_inv _ := by ext; simp, right_inv _ := by ext; simp }
@[simp, grind =] theorem assocMatrixEquiv_apply {A R B' : Type*} (M : EndMat (A × (R × B')))
    (p q : (A × R) × B') :
    assocMatrixEquiv A R B' M p q = M (p.1.1, (p.1.2, p.2)) (q.1.1, (q.1.2, q.2)) := by rfl
@[simp, grind =] theorem assocMatrixEquiv_symm_apply {A R B' : Type*} (N : EndMat ((A × R) × B'))
    (p q : A × (R × B')) :
    (assocMatrixEquiv A R B').symm N p q = N ((p.1, p.2.1), p.2.2) ((q.1, q.2.1), q.2.2) := by rfl
private lemma partialTraceLeft_assocMatrixEquiv {A R B' : Type*} [Fintype A] [Fintype R]
    (M : EndMat (A × (R × B'))) :
    (assocMatrixEquiv A R B' M).partialTraceLeft = M.partialTraceLeft.partialTraceLeft := by
  ext; simp only [Matrix.partialTraceLeft_apply, assocMatrixEquiv_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm
theorem isSemiCausal_of_dilation {A B A' B' R : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [Fintype B'] [DecidableEq B'] [Fintype R] [DecidableEq R]
    {𝒩 : (A × B) ⟶ₘ (A' × B')} {ℰ : (A × R) ⟶ₘ A'} {ℱ : B ⟶ₘ (R × B')}
    (hℰ : IsTracePreserving ℰ) (hEq : ∀ X : EndMat (A × B), 𝒩 X =
      tensorChannel ℰ LinearMap.id (assocMatrixEquiv A R B' (tensorChannel LinearMap.id ℱ X))) :
    IsSemiCausal 𝒩 := fun _ hℳ _ ↦ by
  have htr (Y : EndMat (A × B)) :
      (𝒩 Y).partialTraceLeft = (ℱ Y.partialTraceLeft).partialTraceLeft := by
    rw [hEq Y, partialTraceLeft_tensorChannel_of_isTracePreserving hℰ LinearMap.id,
      LinearMap.id_apply, partialTraceLeft_assocMatrixEquiv,
      partialTraceLeft_tensorChannel_of_isTracePreserving IsTracePreserving.id ℱ]
  rw [htr, htr, partialTraceLeft_tensorChannel_of_isTracePreserving hℳ.isTracePreserving,
    LinearMap.id_apply]
private lemma nonempty_output_of_isTracePreserving {S T : Type*} [Fintype S] [Nonempty S]
    [Fintype T] {Φ : S ⟶ₘ T} (hTP : IsTracePreserving Φ) : Nonempty T := by
  classical
  by_contra hT; rw [not_nonempty_iff] at hT; obtain ⟨s₀⟩ := ‹Nonempty S›
  have h1 := isTracePreserving_iff.mp hTP (Matrix.single s₀ s₀ 1)
  have h0 : (Φ (Matrix.single s₀ s₀ 1)).trace = 0 := by simp [Matrix.trace]
  simp only [trace_single_eq, ↓reduceIte] at h1; exact zero_ne_one (h0.symm.trans h1)
section SemiCausalDilation
variable {A B A' B' : Type u} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
  [Nonempty B] [Fintype A'] [Fintype B'] [DecidableEq B']
theorem exists_semiCausal_dilation {𝒩 : (A × B) ⟶ₘ (A' × B')} (h𝒩 : IsQuantumChannel 𝒩)
    (hsc : IsSemiCausal 𝒩) : ∃ (R : Type u) (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R)
      (ℰ : (A × R) ⟶ₘ A') (ℱ : B ⟶ₘ (R × B')), IsQuantumChannel ℰ ∧ IsIsometricChannel ℱ ∧
        ∀ X : EndMat (A × B), 𝒩 X = tensorChannel ℰ LinearMap.id
          (assocMatrixEquiv A R B' (tensorChannel LinearMap.id ℱ X)) := by
  classical
  obtain ⟨a'₀, b'₀⟩ : Nonempty (A' × B') :=
    nonempty_output_of_isTracePreserving h𝒩.isTracePreserving
  obtain ⟨b₀⟩ := ‹Nonempty B›; have hmarg := isQuantumChannel_marginalChannelB h𝒩
  obtain ⟨K_B, hK_B⟩ := (isCPMap_iff_exists_kraus (marginalChannelB 𝒩)).mp hmarg.isCPMap
  have hK_B_sum := sum_conjTranspose_mul_self_of_kraus K_B hK_B hmarg.isTracePreserving
  obtain ⟨K_N, hK_N⟩ := (isCPMap_iff_exists_kraus 𝒩).mp h𝒩.isCPMap
  let R₀ := B × B'; let E₀ := (A × B) × (A' × B'); let R := R₀ × Option (E₀ × A')
  let V : Mat (R × B') B := Matrix.of fun p b ↦ if p.1.2 = none then K_B p.1.1 p.2 b else 0
  have hV_iso : Vᴴ * V = 1 := by
    ext; rw [← hK_B_sum, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    dsimp only [R]; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_eq_single none (fun _ _ ho ↦ by simp [V, ho]) (by simp)]
    simp [V, Matrix.mul_apply]
  have hV_marg (Y : EndMat B) : (isometricChannel V Y).partialTraceLeft = marginalChannelB 𝒩 Y := by
    ext; rw [hK_B Y, Matrix.partialTraceLeft_apply, Matrix.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_eq_single none (fun _ _ ho ↦ by
      simp [isometricChannel_apply, Matrix.mul_apply, V, ho]) (by simp)]
    simp [isometricChannel_apply, Matrix.mul_apply, V]
  have hcard : Fintype.card (E₀ × A') ≤ Fintype.card (A × R) := by
    have _ : Nonempty R₀ := ⟨(b₀, b'₀)⟩
    have hR : Fintype.card (A × R) =
        Fintype.card A * (Fintype.card R₀ * (Fintype.card (E₀ × A') + 1)) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option]
    rw [hR]; calc Fintype.card (E₀ × A') ≤ 1 * (1 * (Fintype.card (E₀ × A') + 1)) := by omega
      _ ≤ Fintype.card A * (Fintype.card R₀ * (Fintype.card (E₀ × A') + 1)) :=
          Nat.mul_le_mul Fintype.card_pos (Nat.mul_le_mul_right _ Fintype.card_pos)
  let e₁ := Fintype.equivFin (E₀ × A'); let e₂ := Fintype.equivFin (A × R)
  let ι : E₀ × A' ↪ A × R := ⟨fun x ↦ e₂.symm (Fin.castLE hcard (e₁ x)), fun _ _ hxy ↦
    e₁.injective (Fin.ext (by simpa using congrArg (fun z ↦ (e₂ z).val) hxy))⟩
  let N₁ : Mat (A × R) ((A × B) × B') := Matrix.of fun ar p ↦
    ∑ ea' : E₀ × A', if ι ea' = ar then star (K_N ea'.1 (ea'.2, p.2) p.1) else 0
  let N₂ : Mat (A × R) ((A × B) × B') := Matrix.of fun ar p ↦
    if ar.1 = p.1.1 then star (V (ar.2, p.2) p.1.2) else 0
  have hN₁ (ea' : E₀ × A') (p : (A × B) × B') :
      N₁ (ι ea') p = star (K_N ea'.1 (ea'.2, p.2) p.1) := by
    dsimp only [N₁, Matrix.of_apply]
    rw [Finset.sum_eq_single ea' (fun _ _ hx ↦ by simp [ι.injective.eq_iff, hx]) (by simp)]; simp
  have hGram : N₂ᴴ * N₂ = N₁ᴴ * N₁ := by
    ext ⟨⟨a₁, b₁⟩, b'₁⟩ ⟨⟨a₂, b₂⟩, b'₂⟩
    have hL : (N₂ᴴ * N₂) ((a₁, b₁), b'₁) ((a₂, b₂), b'₂) =
        marginalChannelB 𝒩 (Matrix.single (a₁, b₁) (a₂, b₂) 1).partialTraceLeft b'₁ b'₂ := by
      rw [partialTraceLeft_single, ← hV_marg]; simp only [Matrix.mul_apply,
        Matrix.conjTranspose_apply, N₂, Matrix.of_apply, Fintype.sum_prod_type]
      by_cases ha : a₁ = a₂
      · subst ha; simp only [↓reduceIte]
        rw [Finset.sum_eq_single a₁ (fun _ _ hne ↦ by simp [hne]) (by simp)]
        simp [isometricChannel_apply, Matrix.mul_apply, Matrix.single_apply, ite_and]
      · simp only [ha, ↓reduceIte, map_zero]; rw [Matrix.partialTraceLeft_zero, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> grind
    have hR : (N₁ᴴ * N₁) ((a₁, b₁), b'₁) ((a₂, b₂), b'₂) =
        (𝒩 (Matrix.single (a₁, b₁) (a₂, b₂) 1)).partialTraceLeft b'₁ b'₂ := by
      have hsupp (ar) (har : ar ∉ Finset.univ.image ι) :
          star (N₁ ar ((a₁, b₁), b'₁)) * N₁ ar ((a₂, b₂), b'₂) = 0 := by
        have h0 : N₁ ar ((a₂, b₂), b'₂) = 0 := Finset.sum_eq_zero fun ea' _ ↦
          ite_eq_right_iff.mpr fun h ↦
            har (Finset.mem_image.mpr ⟨ea', Finset.mem_univ _, h⟩) |>.elim
        simp [h0]
      rw [Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun ar _ ↦ hsupp ar),
        Finset.sum_image (fun _ _ _ _ h ↦ ι.injective h)]; simp only [hN₁, star_star]
      rw [hK_N, partialTraceLeft_sum_eq, Matrix.sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Matrix.partialTraceLeft_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
    rw [hL, hR, isSemiCausal_iff_partialTraceLeft_eq_marginalChannelB.mp hsc]
  obtain ⟨U, hU⟩ := TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul.mp hGram
  let S : EndMat (A × R) := (U : EndMat (A × R)).map star
  have hS_unit : Sᴴ * S = 1 := by
    ext p q; rw [Matrix.mul_apply, Matrix.one_apply]; simpa [S, Matrix.mul_apply, Matrix.one_apply,
      star_sum] using congrArg (fun M ↦ star (M p q)) (Matrix.mem_unitaryGroup_iff'.mp U.property)
  have hSV (ar : A × R) (a : A) (b : B) (b' : B') : ∑ r : R, S ar (a, r) * V (r, b') b =
      ∑ ea' : E₀ × A', if ι ea' = ar then K_N ea'.1 (ea'.2, b') (a, b) else 0 := by
    have h := congrArg (fun M ↦ star (M ar ((a, b), b'))) hU.symm
    simp only [Matrix.mul_apply, N₁, N₂, Matrix.of_apply, star_sum, star_mul', apply_ite star,
      star_star, star_zero, mul_ite, mul_zero] at h
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a (fun _ _ hne ↦ by simp [hne]) (by simp)] at h
    simpa [S] using h
  let imSet : Finset (A × R) := Finset.univ.image ι; let compSet : Finset (A × R) := .univ \ imSet
  let L : E₀ ⊕ compSet → Mat A' (A × R) := fun
    | .inl e => Matrix.of fun a' ar ↦ S (ι (e, a')) ar
    | .inr x => Matrix.of fun a' ar ↦ if a' = a'₀ then S x.1 ar else 0
  let ℰ : (A × R) ⟶ₘ A' :=
    { toFun Z := ∑ k : E₀ ⊕ compSet, L k * Z * (L k)ᴴ
      map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' _ _ := by simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum] }
  have hL_sum : ∑ k : E₀ ⊕ compSet, (L k)ᴴ * L k = 1 := by
    ext p q; rw [← hS_unit, Matrix.sum_apply, Fintype.sum_sum_type]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply, apply_ite star,
      star_zero]
    have h₁ : ∑ e : E₀, ∑ a' : A', star (S (ι (e, a')) p) * S (ι (e, a')) q =
        ∑ ar ∈ imSet, star (S ar p) * S ar q := by
      rw [← Fintype.sum_prod_type (fun ea' : E₀ × A' ↦ star (S (ι ea') p) * S (ι ea') q),
        Finset.sum_image (fun _ _ _ _ h ↦ ι.injective h)]
    have h₂ : ∑ x : compSet, ∑ a' : A',
          (if a' = a'₀ then star (S x.1 p) else 0) * (if a' = a'₀ then S x.1 q else 0) =
        ∑ ar ∈ compSet, star (S ar p) * S ar q := by
      have hi (x : compSet) : ∑ a' : A',
          (if a' = a'₀ then star (S x.1 p) else 0) * (if a' = a'₀ then S x.1 q else 0) =
            star (S x.1 p) * S x.1 q := by
        rw [Finset.sum_eq_single a'₀ (fun _ _ hne ↦ by simp [hne]) (by simp)]; simp
      simp_rw [hi]; exact Finset.sum_coe_sort compSet fun ar ↦ star (S ar p) * S ar q
    rw [h₁, h₂, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ imSet)]
  have hℰ_chan : IsQuantumChannel ℰ := isQuantumChannel_iff.mpr
    ⟨isCPMap_of_kraus L fun _ ↦ rfl, isTracePreserving_of_kraus L (fun _ ↦ rfl) hL_sum⟩
  let rhsMap : (A × B) ⟶ₘ (A' × B') := (tensorChannel ℰ LinearMap.id).comp
    ((assocMatrixEquiv A R B').toLinearMap.comp (tensorChannel LinearMap.id (isometricChannel V)))
  refine ⟨R, inferInstance, inferInstance, ⟨((b₀, b'₀), none)⟩, ℰ, isometricChannel V, hℰ_chan,
    isIsometricChannel_iff.mpr ⟨V, hV_iso, rfl⟩, linearMap_ext_single (L₁ := 𝒩) (L₂ := rhsMap) ?_⟩
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩
  have hLV_inl (e : E₀) (a' : A') (a : A) (b : B) (b' : B') :
      ∑ r : R, L (.inl e) a' (a, r) * V (r, b') b = K_N e (a', b') (a, b) := by
    dsimp only [L, Matrix.of_apply]; rw [hSV]
    rw [Finset.sum_eq_single (e, a') (fun _ _ hx ↦ by simp [ι.injective.eq_iff, hx]) (by simp)]
    simp
  have hLV_inr (x : compSet) (a' : A') (a : A) (b : B) (b' : B') :
      ∑ r : R, L (.inr x) a' (a, r) * V (r, b') b = 0 := by
    have hx : ∀ ea', ι ea' ≠ x.1 := fun ea' h ↦
      (Finset.mem_sdiff.mp x.2).2 (Finset.mem_image.mpr ⟨ea', Finset.mem_univ _, h⟩)
    have h0 : ∑ r : R, S x.1 (a, r) * V (r, b') b = 0 := by simpa [hx] using hSV x.1 a b b'
    by_cases ha' : a' = a'₀ <;> simp [L, ha', h0]
  simp only [rhsMap, LinearMap.comp_apply, LinearEquiv.coe_coe, tensorChannel_single,
    LinearMap.id_coe, id_eq, isometricChannel_apply]; rw [tensorChannel_def]
  simp only [assocMatrixEquiv_apply, Matrix.kroneckerMap_apply, LinearMap.id_coe, id_eq,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  have hsimp_a : ∑ a : A, ∑ r : R, ∑ a' : A, ∑ r' : R, ∑ b'₃ : B', ∑ b'₄ : B',
        (Matrix.single a₁ a₂ (1 : ℂ) a a' *
          (V * Matrix.single b₁ b₂ (1 : ℂ) * Vᴴ) (r, b'₃) (r', b'₄)) *
        (ℰ (Matrix.single (a, r) (a', r') 1) a'₁ a'₂ * Matrix.single b'₃ b'₄ (1 : ℂ) b'₁ b'₂) =
      ∑ r : R, ∑ r' : R, (V (r, b'₁) b₁ * star (V (r', b'₂) b₂)) *
        ℰ (Matrix.single (a₁, r) (a₂, r') 1) a'₁ a'₂ := by
    rw [Finset.sum_eq_single a₁ (fun a _ ha ↦ by simp [Matrix.single_apply, ha.symm]) (by simp)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single a₂ (fun b _ hb ↦ by simp [Matrix.single_apply, hb.symm]) (by simp)]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [Finset.sum_eq_single b'₁ (fun _ _ hx ↦ by simp [hx]) (by simp),
      Finset.sum_eq_single b'₂ (fun _ _ hy ↦ by simp [hy]) (by simp)]
    have hVs : (V * Matrix.single b₁ b₂ (1 : ℂ) * Vᴴ) (r, b'₁) (r', b'₂) =
        V (r, b'₁) b₁ * star (V (r', b'₂) b₂) := by
      simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
    rw [hVs]; simp
  have hℰ_e (r r' : R) : ℰ (Matrix.single (a₁, r) (a₂, r') 1) a'₁ a'₂ =
      ∑ k : E₀ ⊕ compSet, L k a'₁ (a₁, r) * star (L k a'₂ (a₂, r')) := by
    simp [ℰ, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, ite_and]
  rw [hsimp_a]; simp_rw [hℰ_e, Finset.mul_sum]
  have hswap : ∑ r : R, ∑ r' : R, ∑ k : E₀ ⊕ compSet,
        (V (r, b'₁) b₁ * star (V (r', b'₂) b₂)) * (L k a'₁ (a₁, r) * star (L k a'₂ (a₂, r'))) =
      ∑ k : E₀ ⊕ compSet, (∑ r : R, L k a'₁ (a₁, r) * V (r, b'₁) b₁) *
        star (∑ r' : R, L k a'₂ (a₂, r') * V (r', b'₂) b₂) := by
    symm; simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap, Fintype.sum_sum_type]; simp_rw [hLV_inl, hLV_inr, zero_mul, Finset.sum_const_zero,
    add_zero]; rw [hK_N, Matrix.sum_apply]; symm; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
theorem isSemiCausal_iff_exists_dilation {𝒩 : (A × B) ⟶ₘ (A' × B')} (h𝒩 : IsQuantumChannel 𝒩) :
    IsSemiCausal 𝒩 ↔ ∃ (R : Type u) (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R)
      (ℰ : (A × R) ⟶ₘ A') (ℱ : B ⟶ₘ (R × B')), IsQuantumChannel ℰ ∧ IsIsometricChannel ℱ ∧
        ∀ X : EndMat (A × B), 𝒩 X = tensorChannel ℰ LinearMap.id
          (assocMatrixEquiv A R B' (tensorChannel LinearMap.id ℱ X)) :=
  ⟨exists_semiCausal_dilation h𝒩, fun ⟨R, hFR, hDR, _, ℰ, ℱ, hℰ, _, hEq⟩ ↦
    @isSemiCausal_of_dilation A B A' B' R _ _ _ _ _ _ _ hFR hDR 𝒩 ℰ ℱ hℰ.isTracePreserving hEq⟩
theorem exists_semiCausal_dilation_same {𝒩 : (A × B) ⟶ₘ (A × B')} (h𝒩 : IsQuantumChannel 𝒩)
    (hsc : IsSemiCausal 𝒩) : ∃ (R : Type u) (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R)
      (ℰ : (A × R) ⟶ₘ A) (ℱ : B ⟶ₘ (R × B')), IsQuantumChannel ℰ ∧ IsIsometricChannel ℱ ∧
        ∀ X : EndMat (A × B), 𝒩 X = tensorChannel ℰ LinearMap.id
          (assocMatrixEquiv A R B' (tensorChannel LinearMap.id ℱ X)) :=
  exists_semiCausal_dilation h𝒩 hsc
theorem exists_semiCausal_dilation_partialTraceRight [DecidableEq A']
    {𝒩 : (A × B) ⟶ₘ (A' × B')} (h𝒩 : IsQuantumChannel 𝒩) (hsc : IsSemiCausal 𝒩) :
    ∃ (R : Type u) (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R)
      (ℰ_dil : (A × R) ⟶ₘ (A' × R)) (ℱ : B ⟶ₘ (R × B')),
      IsQuantumChannel ℰ_dil ∧ IsIsometricChannel ℱ ∧ ∀ X : EndMat (A × B), 𝒩 X =
        tensorChannel (partialTraceRightMap A' R) LinearMap.id (tensorChannel ℰ_dil LinearMap.id
          (assocMatrixEquiv A R B' (tensorChannel LinearMap.id ℱ X))) := by
  classical
  obtain ⟨R, hFR, hDR, ⟨r₀⟩, ℰ, ℱ, hℰ, hℱ, hEq⟩ := exists_semiCausal_dilation h𝒩 hsc
  let _ : Fintype R := hFR; let _ : DecidableEq R := hDR
  obtain ⟨K, hK⟩ := (isCPMap_iff_exists_kraus ℰ).mp hℰ.isCPMap
  let K_dil : (A × R) × A' → Mat (A' × R) (A × R) :=
    fun s ↦ Matrix.of fun p q ↦ if p.2 = r₀ then K s p.1 q else 0
  let ℰ_dil : (A × R) ⟶ₘ (A' × R) := (kroneckerLeftLin (basisState r₀)).comp ℰ
  have hkr (Z : EndMat (A × R)) : ℰ_dil Z = ∑ s, K_dil s * Z * (K_dil s)ᴴ := by
    ext ⟨_, r₁⟩ ⟨_, r₂⟩; simp only [ℰ_dil, kroneckerLeftLin, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.kroneckerMap_apply, hK Z, Matrix.sum_apply, Finset.sum_mul,
      basisState_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hr₁ : r₁ = r₀ <;> by_cases hr₂ : r₂ = r₀
    · subst hr₁ hr₂; simp [K_dil, Matrix.mul_apply]
    · simp [K_dil, Matrix.mul_apply, hr₁, hr₂, Ne.symm hr₂]
    · simp [K_dil, Matrix.mul_apply, hr₁, Ne.symm hr₁]
    · simp [K_dil, Matrix.mul_apply, hr₁, Ne.symm hr₁]
  have hpt (Z : EndMat (A × R)) : (ℰ_dil Z).partialTraceRight = ℰ Z := by
    change (ℰ Z ⊗ₖ basisState r₀).partialTraceRight = ℰ Z
    rw [Matrix.partialTraceRight_kronecker, (isDensityMatrix_basisState r₀).trace, one_smul]
  refine ⟨R, hFR, hDR, ⟨r₀⟩, ℰ_dil, ℱ, isQuantumChannel_iff.mpr ⟨isCPMap_of_kraus K_dil hkr,
    isTracePreserving_iff.mpr fun Z ↦ by rw [← Matrix.trace_partialTraceRight, hpt,
      isTracePreserving_iff.mp hℰ.isTracePreserving]⟩, hℱ, fun X ↦ ?_⟩
  have hcomp : (partialTraceRightMap A' R).comp ℰ_dil = ℰ := LinearMap.ext hpt
  rw [tensorChannel_comp, hcomp, LinearMap.comp_id, hEq X]
end SemiCausalDilation

/-! ### Lemma 2: Choi Matrix Characterization of Semi-Causality -/
section ChoiSemiCausal
variable {A B A' B' : Type*} [DecidableEq A] [DecidableEq B] [Fintype A']
/-- Reduced Choi matrix $J^{\mathcal{N}}_{ABB'}$ tracing out `A'`, indexed on `A × (B × B')`. -/
def reducedChoiABB' (𝒩 : (A × B) ⟶ₘ (A' × B')) : EndMat (A × (B × B')) := Matrix.of fun p q ↦
  ∑ a' : A', choiMatrix 𝒩 ((p.1, p.2.1), (a', p.2.2)) ((q.1, q.2.1), (a', q.2.2))
theorem reducedChoiABB'_def (𝒩 : (A × B) ⟶ₘ (A' × B')) : reducedChoiABB' 𝒩 = Matrix.of fun p q ↦
    ∑ a' : A', choiMatrix 𝒩 ((p.1, p.2.1), (a', p.2.2)) ((q.1, q.2.1), (a', q.2.2)) := by rfl
@[simp, grind =] theorem reducedChoiABB'_apply (𝒩 : (A × B) ⟶ₘ (A' × B')) (p q : A × (B × B')) :
    reducedChoiABB' 𝒩 p q =
      (𝒩 (Matrix.single (p.1, p.2.1) (q.1, q.2.1) 1)).partialTraceLeft p.2.2 q.2.2 := by
  simp [reducedChoiABB', Matrix.partialTraceLeft_apply]
variable [Fintype A]
/-- Reduced Choi matrix $J^{\mathcal{N}}_{BB'}$ tracing out `A` and `A'`. -/
def reducedChoiBB' (𝒩 : (A × B) ⟶ₘ (A' × B')) : EndMat (B × B') :=
  (reducedChoiABB' 𝒩).partialTraceLeft
theorem reducedChoiBB'_def (𝒩 : (A × B) ⟶ₘ (A' × B')) :
    reducedChoiBB' 𝒩 = (reducedChoiABB' 𝒩).partialTraceLeft := by rfl
@[simp, grind =] theorem reducedChoiBB'_apply (𝒩 : (A × B) ⟶ₘ (A' × B')) (p q : B × B') :
    reducedChoiBB' 𝒩 p q =
      ∑ a : A, (𝒩 (Matrix.single (a, p.1) (a, q.1) 1)).partialTraceLeft p.2 q.2 := by
  simp [reducedChoiBB', Matrix.partialTraceLeft_apply]
private lemma maxMixedState_kronecker_single_eq_sum (b₁ b₂ : B) :
    maxMixedState A ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ) =
      (Fintype.card A : ℂ)⁻¹ • ∑ a : A, Matrix.single (a, b₁) (a, b₂) (1 : ℂ) := by
  ext ⟨a₁, _⟩ ⟨a₂, _⟩; simp only [Matrix.kroneckerMap_apply, maxMixedState_apply,
    Matrix.single_apply, Matrix.smul_apply, Matrix.sum_apply, Prod.ext_iff, smul_eq_mul]
  by_cases ha : a₁ = a₂
  · subst ha; simp only [↓reduceIte]
    rw [Finset.sum_eq_single a₁ (fun _ _ hne ↦ by simp [hne]) (by simp)]; simp
  · simp only [ha, ↓reduceIte, zero_mul]; symm; rw [mul_eq_zero]; right
    exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> grind
variable [Nonempty A]
theorem reducedChoiBB'_eq_card_smul_choiMatrix_marginalChannelB (𝒩 : (A × B) ⟶ₘ (A' × B')) :
    reducedChoiBB' 𝒩 = (Fintype.card A : ℂ) • choiMatrix (marginalChannelB 𝒩) := by
  have hcard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext ⟨_, _⟩ ⟨_, _⟩; simp only [reducedChoiBB'_apply, Matrix.smul_apply, choiMatrix_apply,
    marginalChannelB_apply, maxMixedState_kronecker_single_eq_sum, LinearMap.map_smul, map_sum,
    Matrix.partialTraceLeft_smul, partialTraceLeft_sum_eq, Matrix.sum_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
theorem isSemiCausal_iff_reducedChoiABB' [Fintype B] {𝒩 : (A × B) ⟶ₘ (A' × B')} :
    IsSemiCausal 𝒩 ↔ reducedChoiABB' 𝒩 = maxMixedState A ⊗ₖ reducedChoiBB' 𝒩 := by
  rw [isSemiCausal_iff_partialTraceLeft_eq_marginalChannelB]
  have hcard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun h ↦ ?_, fun h ↦ linearMap_ext_single (L₁ := (partialTraceLeftMap A' B').comp 𝒩)
    (L₂ := (marginalChannelB 𝒩).comp (partialTraceLeftMap A B)) ?_⟩
  · ext ⟨a₁, _, _⟩ ⟨a₂, _, _⟩
    rw [reducedChoiABB'_apply, h, reducedChoiBB'_eq_card_smul_choiMatrix_marginalChannelB,
      partialTraceLeft_single]; dsimp only [Matrix.kroneckerMap_apply, Matrix.smul_apply,
        smul_eq_mul]; rw [maxMixedState_apply, choiMatrix_apply]
    by_cases ha : a₁ = a₂
    · simp only [ha, ↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
    · simp [ha]
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; ext b'₁ b'₂
    have hentry := congrArg (fun M ↦ M (a₁, (b₁, b'₁)) (a₂, (b₂, b'₂))) h
    rw [reducedChoiABB'_apply, Matrix.kroneckerMap_apply,
      reducedChoiBB'_eq_card_smul_choiMatrix_marginalChannelB] at hentry
    dsimp only [Matrix.smul_apply, smul_eq_mul] at hentry
    rw [maxMixedState_apply, choiMatrix_apply] at hentry
    simp only [LinearMap.comp_apply, partialTraceLeftMap_apply, hentry, partialTraceLeft_single]
    by_cases ha : a₁ = a₂
    · simp only [ha, ↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
    · simp [ha]
theorem IsSemiCausal.reducedChoiABB'_eq [Fintype B] {𝒩 : (A × B) ⟶ₘ (A' × B')}
    (hsc : IsSemiCausal 𝒩) : reducedChoiABB' 𝒩 = maxMixedState A ⊗ₖ reducedChoiBB' 𝒩 :=
  isSemiCausal_iff_reducedChoiABB'.mp hsc
end ChoiSemiCausal

/-! ### Definition 2 & Lemma 3: Conditionally Unital Channels and Choi Factorization -/
private lemma linearMap_eq_zero_of_isDensityMatrix {B V : Type*} [Fintype B] [AddCommGroup V]
    [Module ℂ V] {L : EndMat B →ₗ[ℂ] V} (hL : ∀ ρ : EndMat B, ρ.IsDensityMatrix → L ρ = 0)
    (Y : EndMat B) : L Y = 0 := by
  classical
  refine linearMap_ext_single (L₂ := 0) (fun b₁ b₂ ↦ ?_) Y
  if hb : b₁ = b₂ then
    subst hb; rw [LinearMap.zero_apply, ← basisState_def]
    exact hL (basisState b₁) (isDensityMatrix_basisState b₁)
  else
    rw [LinearMap.zero_apply]; have hb' : b₂ ≠ b₁ := Ne.symm hb
    have hphase (ζ : ℂ) (hζ : ζ * star ζ = 1) :
        star ζ • L (Matrix.single b₁ b₂ 1) + ζ • L (Matrix.single b₂ b₁ 1) = 0 := by
      let ψ : B → ℂ := fun b ↦ if b₁ = b then 1 else if b₂ = b then ζ else 0
      let M : EndMat B := Matrix.vecMulVec ψ (star ψ)
      have hdecomp : M = Matrix.single b₁ b₁ 1 + Matrix.single b₂ b₂ 1 +
          star ζ • Matrix.single b₁ b₂ 1 + ζ • Matrix.single b₂ b₁ 1 := by
        ext; simp only [M, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ψ, apply_ite star, star_one,
          star_zero]; split_ifs <;> grind
      have hM_tr : M.trace = 2 := by
        rw [hdecomp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
          Matrix.trace_smul]; simp only [trace_single_eq, ↓reduceIte, hb, hb', smul_zero, add_zero]
        norm_num
      have hdens : ((2⁻¹ : ℝ) • M).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
        ⟨(Matrix.posSemidef_vecMulVec_self_star ψ).smul (by positivity), by
          rw [Matrix.trace_smul, hM_tr, Complex.real_smul]; norm_num⟩
      have hs : L ((2⁻¹ : ℂ) • M) = 0 :=
        (show (2⁻¹ : ℂ) • M = (2⁻¹ : ℝ) • M by ext; simp [Complex.real_smul]) ▸ hL _ hdens
      have h0 : L M = 0 := (smul_eq_zero.mp (LinearMap.map_smul L _ M ▸ hs)).resolve_left
        (by norm_num)
      have hd₁ := basisState_def b₁ ▸ hL (basisState b₁) (isDensityMatrix_basisState b₁)
      have hd₂ := basisState_def b₂ ▸ hL (basisState b₂) (isDensityMatrix_basisState b₂)
      rw [hdecomp, map_add, map_add, map_add, hd₁, hd₂, zero_add, zero_add, LinearMap.map_smul,
        LinearMap.map_smul] at h0; exact h0
    have h₁ := hphase 1 (by simp); simp only [star_one, one_smul] at h₁
    have h₂ := congrArg (fun v ↦ Complex.I • v) (hphase Complex.I (by simp))
    simp only [Complex.star_def, Complex.conj_I, smul_add, smul_smul, mul_neg, Complex.I_mul_I,
      neg_one_smul, smul_zero] at h₂
    have hsum : (2 : ℂ) • L (Matrix.single b₁ b₂ 1) = 0 := by
      have hadd := congrArg₂ (· + ·) h₁ h₂
      simpa [two_smul, add_add_add_comm] using hadd
    exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero
section ConditionallyUnital
variable {A B A' B' : Type*} [Fintype A] [DecidableEq A]
section CUBasic
variable [Fintype B] [Fintype A'] [DecidableEq A'] [Fintype B']
/-- A bipartite map $\mathcal{N}_{AB \to A'B'}$ is conditionally unital if for every state $\rho_B$
on `B`, $\mathcal{N}(\mathbf{u}_A \otimes \rho_B) = \mathbf{u}_{A'} \otimes \sigma_{B'}$ for some
state $\sigma_{B'}$ on `B'`. -/
def IsConditionallyUnital (𝒩 : (A × B) ⟶ₘ (A' × B')) : Prop :=
  ∀ ρ : EndMat B, ρ.IsDensityMatrix →
    ∃ σ : EndMat B', σ.IsDensityMatrix ∧ 𝒩 (maxMixedState A ⊗ₖ ρ) = maxMixedState A' ⊗ₖ σ
theorem isConditionallyUnital_def (𝒩 : (A × B) ⟶ₘ (A' × B')) : IsConditionallyUnital 𝒩 =
    (∀ ρ : EndMat B, ρ.IsDensityMatrix → ∃ σ : EndMat B', σ.IsDensityMatrix ∧
      𝒩 (maxMixedState A ⊗ₖ ρ) = maxMixedState A' ⊗ₖ σ) := by rfl
theorem isConditionallyUnital_iff {𝒩 : (A × B) ⟶ₘ (A' × B')} : IsConditionallyUnital 𝒩 ↔
    ∀ ρ : EndMat B, ρ.IsDensityMatrix → ∃ σ : EndMat B', σ.IsDensityMatrix ∧
      𝒩 (maxMixedState A ⊗ₖ ρ) = maxMixedState A' ⊗ₖ σ := by rfl
theorem IsConditionallyUnital.apply_maxMixedState_kronecker [Nonempty A']
    {𝒩 : (A × B) ⟶ₘ (A' × B')} (hcu : IsConditionallyUnital 𝒩) (Y : EndMat B) :
    𝒩 (maxMixedState A ⊗ₖ Y) = maxMixedState A' ⊗ₖ marginalChannelB 𝒩 Y := by
  let diffMap : B ⟶ₘ (A' × B') := 𝒩.comp (kroneckerRightLin (maxMixedState A)) -
    (kroneckerRightLin (maxMixedState A')).comp (marginalChannelB 𝒩)
  refine sub_eq_zero.mp (linearMap_eq_zero_of_isDensityMatrix (L := diffMap) (fun ρ hρ ↦ ?_) Y)
  obtain ⟨σ, _, hEq⟩ := hcu ρ hρ
  have hσ : marginalChannelB 𝒩 ρ = σ := by
    rw [marginalChannelB_apply, hEq, Matrix.partialTraceLeft_kronecker, trace_maxMixedState,
      one_smul]
  change 𝒩 (maxMixedState A ⊗ₖ ρ) - maxMixedState A' ⊗ₖ marginalChannelB 𝒩 ρ = 0
  rw [hσ, hEq, sub_self]
end CUBasic
/-- Reduced Choi matrix $J^{\mathcal{N}}_{B\tilde{A}B'}$ tracing out `A`, on `(B × B') × A'`. -/
def reducedChoiBA'B' [DecidableEq B] (𝒩 : (A × B) ⟶ₘ (A' × B')) : EndMat ((B × B') × A') :=
  Matrix.of fun p q ↦ ∑ a : A, choiMatrix 𝒩 ((a, p.1.1), (p.2, p.1.2)) ((a, q.1.1), (q.2, q.1.2))
theorem reducedChoiBA'B'_def [DecidableEq B] (𝒩 : (A × B) ⟶ₘ (A' × B')) :
    reducedChoiBA'B' 𝒩 = Matrix.of fun p q ↦
      ∑ a : A, choiMatrix 𝒩 ((a, p.1.1), (p.2, p.1.2)) ((a, q.1.1), (q.2, q.1.2)) := by rfl
@[simp, grind =] theorem reducedChoiBA'B'_apply [DecidableEq B] (𝒩 : (A × B) ⟶ₘ (A' × B'))
    (p q : (B × B') × A') : reducedChoiBA'B' 𝒩 p q =
      ∑ a : A, 𝒩 (Matrix.single (a, p.1.1) (a, q.1.1) 1) (p.2, p.1.2) (q.2, q.1.2) := by
  simp [reducedChoiBA'B']
@[simp] theorem partialTraceRight_reducedChoiBA'B' [DecidableEq B] [Fintype A']
    (𝒩 : (A × B) ⟶ₘ (A' × B')) :
    (reducedChoiBA'B' 𝒩).partialTraceRight = reducedChoiBB' 𝒩 := by
  ext; simp only [Matrix.partialTraceRight_apply, reducedChoiBA'B'_apply, reducedChoiBB'_apply,
    Matrix.partialTraceLeft_apply]; exact Finset.sum_comm
theorem isConditionallyUnital_iff_reducedChoiBA'B' [Nonempty A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Nonempty A'] [Fintype B'] {𝒩 : (A × B) ⟶ₘ (A' × B')}
    (h𝒩 : IsQuantumChannel 𝒩) :
    IsConditionallyUnital 𝒩 ↔ reducedChoiBA'B' 𝒩 = reducedChoiBB' 𝒩 ⊗ₖ maxMixedState A' := by
  have hcard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hentry_eq (b₁ b₂ : B) (a'₁ a'₂ : A') (b'₁ b'₂ : B') :
      reducedChoiBA'B' 𝒩 ((b₁, b'₁), a'₁) ((b₂, b'₂), a'₂) = (Fintype.card A : ℂ) *
        𝒩 (maxMixedState A ⊗ₖ Matrix.single b₁ b₂ 1) (a'₁, b'₁) (a'₂, b'₂) := by
    rw [maxMixedState_kronecker_single_eq_sum, LinearMap.map_smul, map_sum]
    simp only [reducedChoiBA'B'_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
  refine ⟨fun hcu ↦ ?_, fun hchoi ρ hρ ↦ ?_⟩
  · ext ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
    rw [hentry_eq, hcu.apply_maxMixedState_kronecker,
      reducedChoiBB'_eq_card_smul_choiMatrix_marginalChannelB]
    simp [Matrix.kroneckerMap_apply, mul_left_comm, mul_comm]
  · refine ⟨marginalChannelB 𝒩 ρ, (isQuantumChannel_marginalChannelB h𝒩).isDensityMatrix hρ,
      linearMap_ext_single (L₁ := 𝒩.comp (kroneckerRightLin (maxMixedState A)))
        (L₂ := (kroneckerRightLin (maxMixedState A')).comp (marginalChannelB 𝒩))
        (fun b₁ b₂ ↦ ?_) ρ⟩
    ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩
    have h₁ := congrArg (fun M ↦ M ((b₁, b'₁), a'₁) ((b₂, b'₂), a'₂)) hchoi
    rw [hentry_eq, Matrix.kroneckerMap_apply,
      reducedChoiBB'_eq_card_smul_choiMatrix_marginalChannelB] at h₁
    simp only [kroneckerRightLin, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.smul_apply, choiMatrix_apply, smul_eq_mul, Matrix.kroneckerMap_apply] at h₁ ⊢
    exact mul_left_cancel₀ hcard (h₁.trans (by ring))
end ConditionallyUnital

/-! ### Definition 3: CUSC Channels and Quantum Conditional Majorization -/
section CUSCOps
variable {A B A' B' A'' B'' : Type*} [Fintype A] [DecidableEq A] [Fintype B]
section CUSCBasic
variable [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] {𝒩 : (A × B) ⟶ₘ (A' × B')}
/-- A bipartite map $\mathcal{N}_{AB \to A'B'}$ is a CUSC channel if it is a quantum channel,
$A \not\to B'$ semi-causal, and conditionally unital. -/
def IsCUSC (𝒩 : (A × B) ⟶ₘ (A' × B')) : Prop :=
  IsQuantumChannel 𝒩 ∧ IsSemiCausal 𝒩 ∧ IsConditionallyUnital 𝒩
theorem isCUSC_def (𝒩 : (A × B) ⟶ₘ (A' × B')) :
    IsCUSC 𝒩 = (IsQuantumChannel 𝒩 ∧ IsSemiCausal 𝒩 ∧ IsConditionallyUnital 𝒩) := by rfl
theorem isCUSC_iff : IsCUSC 𝒩 ↔ IsQuantumChannel 𝒩 ∧ IsSemiCausal 𝒩 ∧ IsConditionallyUnital 𝒩 := by
  rfl
theorem IsCUSC.isQuantumChannel (h : IsCUSC 𝒩) : IsQuantumChannel 𝒩 := h.1
theorem IsCUSC.isSemiCausal (h : IsCUSC 𝒩) : IsSemiCausal 𝒩 := h.2.1
theorem IsCUSC.isConditionallyUnital (h : IsCUSC 𝒩) : IsConditionallyUnital 𝒩 := h.2.2
end CUSCBasic
theorem IsSemiCausal.id [DecidableEq B] : IsSemiCausal (LinearMap.id : (A × B) ⟶ₘ (A × B)) := by
  intro _ hℳ X
  simpa using partialTraceLeft_tensorChannel_of_isTracePreserving hℳ.isTracePreserving
    (LinearMap.id : B ⟶ₘ B) X
theorem IsConditionallyUnital.id : IsConditionallyUnital (LinearMap.id : (A × B) ⟶ₘ (A × B)) :=
  fun ρ hρ ↦ ⟨ρ, hρ, rfl⟩
theorem IsCUSC.id [DecidableEq B] : IsCUSC (LinearMap.id : (A × B) ⟶ₘ (A × B)) :=
  ⟨IsQuantumChannel.id, IsSemiCausal.id, IsConditionallyUnital.id⟩
theorem IsSemiCausal.comp [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] [Fintype A''] {𝒩₂ : (A' × B') ⟶ₘ (A'' × B'')} {𝒩₁ : (A × B) ⟶ₘ (A' × B')}
    (h₂ : IsSemiCausal 𝒩₂) (h₁ : IsSemiCausal 𝒩₁) : IsSemiCausal (𝒩₂.comp 𝒩₁) := fun ℳ hℳ X ↦ by
  by_cases hNE : Nonempty A'
  · rw [LinearMap.comp_apply, LinearMap.comp_apply,
      isSemiCausal_iff_partialTraceLeft_eq_marginalChannelB.mp h₂,
      isSemiCausal_iff_partialTraceLeft_eq_marginalChannelB.mp h₂, h₁ ℳ hℳ X]
  · have _ : IsEmpty (A' × B') := ⟨fun p ↦ hNE ⟨p.1⟩⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Subsingleton.elim (𝒩₁ _) (𝒩₁ X)]
theorem IsConditionallyUnital.comp [Fintype A'] [DecidableEq A'] [Fintype B'] [Fintype A'']
    [DecidableEq A''] [Fintype B''] {𝒩₂ : (A' × B') ⟶ₘ (A'' × B'')} {𝒩₁ : (A × B) ⟶ₘ (A' × B')}
    (h₂ : IsConditionallyUnital 𝒩₂) (h₁ : IsConditionallyUnital 𝒩₁) :
    IsConditionallyUnital (𝒩₂.comp 𝒩₁) := fun ρ hρ ↦ by
  obtain ⟨σ₁, hσ₁, heq₁⟩ := h₁ ρ hρ; obtain ⟨σ₂, hσ₂, heq₂⟩ := h₂ σ₁ hσ₁
  exact ⟨σ₂, hσ₂, by rw [LinearMap.comp_apply, heq₁, heq₂]⟩
theorem IsCUSC.comp [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    [Fintype A''] [DecidableEq A''] [Fintype B''] {𝒩₂ : (A' × B') ⟶ₘ (A'' × B'')}
    {𝒩₁ : (A × B) ⟶ₘ (A' × B')} (h₂ : IsCUSC 𝒩₂) (h₁ : IsCUSC 𝒩₁) : IsCUSC (𝒩₂.comp 𝒩₁) :=
  ⟨h₂.1.comp h₁.1, h₂.2.1.comp h₁.2.1, h₂.2.2.comp h₁.2.2⟩
theorem isCUSC_tensorChannel_of_map_maxMixedState [DecidableEq B] [Fintype A'] [DecidableEq A']
    [Fintype B'] {Φ : A ⟶ₘ A'} {Ψ : B ⟶ₘ B'} (hΦ : IsQuantumChannel Φ) (hΨ : IsQuantumChannel Ψ)
    (hunital : Φ (maxMixedState A) = maxMixedState A') : IsCUSC (tensorChannel Φ Ψ) :=
  ⟨hΦ.tensorChannel hΨ, fun _ hℳ X ↦ by
    rw [tensorChannel_comp, show Ψ.comp LinearMap.id = Ψ from LinearMap.comp_id Ψ,
      partialTraceLeft_tensorChannel_of_isTracePreserving
        (hΦ.isTracePreserving.comp hℳ.isTracePreserving) Ψ X,
      partialTraceLeft_tensorChannel_of_isTracePreserving hΦ.isTracePreserving Ψ X],
    fun ρ hρ ↦ ⟨Ψ ρ, hΨ.isDensityMatrix hρ, by rw [tensorChannel_kronecker, hunital]⟩⟩
theorem isCUSC_id_tensorChannel [DecidableEq B] [Fintype B'] {Φ : B ⟶ₘ B'}
    (hΦ : IsQuantumChannel Φ) : IsCUSC (tensorChannel (LinearMap.id : A ⟶ₘ A) Φ) :=
  isCUSC_tensorChannel_of_map_maxMixedState IsQuantumChannel.id hΦ rfl
theorem isCUSC_unitary_tensorChannel [DecidableEq B] [Fintype B'] {𝒰 : A ⟶ₘ A} {Φ : B ⟶ₘ B'}
    (h𝒰 : IsUnitaryChannel 𝒰) (hΦ : IsQuantumChannel Φ) : IsCUSC (tensorChannel 𝒰 Φ) := by
  rcases isUnitaryChannel_iff.mp h𝒰 with ⟨U, hU, rfl⟩
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  exact isCUSC_tensorChannel_of_map_maxMixedState h𝒰.isQuantumChannel hΦ (by
    rw [isometricChannel_apply, maxMixedState_def, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU])
theorem IsCUSC.map_maxMixedState_kronecker_partialTraceLeft [Nonempty A] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Nonempty A'] [Fintype B'] {𝒩 : (A × B) ⟶ₘ (A' × B')}
    (h𝒩 : IsCUSC 𝒩) (ρ : EndMat (A × B)) :
    𝒩 (maxMixedState A ⊗ₖ ρ.partialTraceLeft) = maxMixedState A' ⊗ₖ (𝒩 ρ).partialTraceLeft := by
  rw [h𝒩.isConditionallyUnital.apply_maxMixedState_kronecker,
    isSemiCausal_iff_partialTraceLeft_eq_marginalChannelB.mp h𝒩.isSemiCausal ρ]
end CUSCOps
private lemma card_le_and_mul_conjTranspose_of_isometry {A A' : Type*} [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] {V : Mat A' A} (hV : Vᴴ * V = 1) :
    Fintype.card A ≤ Fintype.card A' ∧ (Fintype.card A = Fintype.card A' → V * Vᴴ = 1) := by
  let Q : EndMat A' := 1 - V * Vᴴ
  have hPP : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc V, ← Matrix.mul_assoc Vᴴ V Vᴴ, hV, Matrix.one_mul]
  have hQ_sq : Qᴴ * Q = Q := by
    rw [show Qᴴ = Q by simp [Q, Matrix.conjTranspose_mul]]
    simp only [Q, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hPP, sub_self, sub_zero]
  have htr_re : ((Qᴴ * Q).trace).re = (Fintype.card A' : ℝ) - (Fintype.card A : ℝ) := by
    rw [hQ_sq]; have hVV : (V * Vᴴ).trace = (Fintype.card A : ℂ) := by
      rw [Matrix.trace_mul_comm, hV, Matrix.trace_one]
    simp [Q, Matrix.trace_sub, hVV]
  have hsum_sq : ((Qᴴ * Q).trace).re = ∑ i : A', ∑ k : A', Complex.normSq (Q k i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hnn : 0 ≤ ∑ i : A', ∑ k : A', Complex.normSq (Q k i) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  refine ⟨by exact_mod_cast (sub_nonneg.mp (htr_re ▸ hsum_sq ▸ hnn)), fun hcard ↦ ?_⟩
  have hzero : ∑ i : A', ∑ k : A', Complex.normSq (Q k i) = 0 := by
    rw [← hsum_sq, htr_re, hcard, sub_self]
  refine (sub_eq_zero.mp ?_).symm; ext k i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hzero i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Complex.normSq_nonneg _).mp hi k (Finset.mem_univ k))
theorem IsIsometricChannel.card_le {A A' : Type*} [Fintype A] [DecidableEq A] [Fintype A']
    {𝒱 : A ⟶ₘ A'} (h𝒱 : IsIsometricChannel 𝒱) : Fintype.card A ≤ Fintype.card A' := by
  classical
  rcases isIsometricChannel_iff.mp h𝒱 with ⟨V, hV, _⟩
  exact (card_le_and_mul_conjTranspose_of_isometry hV).1
section CondMaj
variable {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A']
  [DecidableEq A'] [Fintype B'] [DecidableEq B']
/-- Quantum conditional majorization $\sigma_{A'B'} \precsim_A \rho_{AB}$. -/
def ConditionallyMajorizedBy (σ : EndMat (A' × B')) (ρ : EndMat (A × B)) : Prop :=
  (Fintype.card A ≤ Fintype.card A' ∧ ∃ (𝒱 : A ⟶ₘ A') (𝒩 : (A × B) ⟶ₘ (A × B')),
    IsIsometricChannel 𝒱 ∧ IsCUSC 𝒩 ∧ σ = tensorChannel 𝒱 LinearMap.id (𝒩 ρ)) ∨
  (Fintype.card A' ≤ Fintype.card A ∧ ∃ (𝒰 : A' ⟶ₘ A) (𝒩 : (A × B) ⟶ₘ (A × B')),
    IsIsometricChannel 𝒰 ∧ IsCUSC 𝒩 ∧ tensorChannel 𝒰 LinearMap.id σ = 𝒩 ρ)
/-- Dual direction $\rho_{AB} \succsim_A \sigma_{A'B'}$ of quantum conditional majorization. -/
def ConditionallyMajorizes (ρ : EndMat (A × B)) (σ : EndMat (A' × B')) : Prop :=
  ConditionallyMajorizedBy σ ρ
theorem conditionallyMajorizedBy_def (σ : EndMat (A' × B')) (ρ : EndMat (A × B)) :
    ConditionallyMajorizedBy σ ρ =
      ((Fintype.card A ≤ Fintype.card A' ∧ ∃ (𝒱 : A ⟶ₘ A') (𝒩 : (A × B) ⟶ₘ (A × B')),
        IsIsometricChannel 𝒱 ∧ IsCUSC 𝒩 ∧ σ = tensorChannel 𝒱 LinearMap.id (𝒩 ρ)) ∨
      (Fintype.card A' ≤ Fintype.card A ∧ ∃ (𝒰 : A' ⟶ₘ A) (𝒩 : (A × B) ⟶ₘ (A × B')),
        IsIsometricChannel 𝒰 ∧ IsCUSC 𝒩 ∧ tensorChannel 𝒰 LinearMap.id σ = 𝒩 ρ)) := by rfl
theorem conditionallyMajorizedBy_iff {σ : EndMat (A' × B')} {ρ : EndMat (A × B)} :
    ConditionallyMajorizedBy σ ρ ↔
      (Fintype.card A ≤ Fintype.card A' ∧ ∃ (𝒱 : A ⟶ₘ A') (𝒩 : (A × B) ⟶ₘ (A × B')),
        IsIsometricChannel 𝒱 ∧ IsCUSC 𝒩 ∧ σ = tensorChannel 𝒱 LinearMap.id (𝒩 ρ)) ∨
      (Fintype.card A' ≤ Fintype.card A ∧ ∃ (𝒰 : A' ⟶ₘ A) (𝒩 : (A × B) ⟶ₘ (A × B')),
        IsIsometricChannel 𝒰 ∧ IsCUSC 𝒩 ∧ tensorChannel 𝒰 LinearMap.id σ = 𝒩 ρ) := by rfl
theorem conditionallyMajorizes_def (ρ : EndMat (A × B)) (σ : EndMat (A' × B')) :
    ConditionallyMajorizes ρ σ = ConditionallyMajorizedBy σ ρ := by rfl
theorem conditionallyMajorizes_iff {ρ : EndMat (A × B)} {σ : EndMat (A' × B')} :
    ConditionallyMajorizes ρ σ ↔ ConditionallyMajorizedBy σ ρ := by rfl
theorem conditionallyMajorizedBy_of_card_eq_iff (hcard : Fintype.card A = Fintype.card A')
    {σ : EndMat (A' × B')} {ρ : EndMat (A × B)} : ConditionallyMajorizedBy σ ρ ↔
      ∃ (𝒱 : A ⟶ₘ A') (𝒩 : (A × B) ⟶ₘ (A × B')),
        IsIsometricChannel 𝒱 ∧ IsCUSC 𝒩 ∧ σ = tensorChannel 𝒱 LinearMap.id (𝒩 ρ) := by
  refine ⟨fun h ↦ ?_, fun ⟨𝒱, 𝒩, h𝒱, h𝒩, hEq⟩ ↦ Or.inl ⟨hcard.le, 𝒱, 𝒩, h𝒱, h𝒩, hEq⟩⟩
  rcases h with ⟨_, 𝒱, 𝒩, h𝒱, h𝒩, hEq⟩ | ⟨_, 𝒰, 𝒩, h𝒰, h𝒩, hEq⟩
  · exact ⟨𝒱, 𝒩, h𝒱, h𝒩, hEq⟩
  · rcases isIsometricChannel_iff.mp h𝒰 with ⟨U, hU, rfl⟩
    have hUU : U * Uᴴ = 1 := (card_le_and_mul_conjTranspose_of_isometry hU).2 hcard.symm
    refine ⟨isometricChannel Uᴴ, 𝒩, isIsometricChannel_iff.mpr ⟨Uᴴ, by simpa using hUU, rfl⟩,
      h𝒩, ?_⟩
    have hid : (isometricChannel Uᴴ).comp (isometricChannel U) = LinearMap.id := by
      ext X i j; simp [isometricChannel_apply, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U X, hU]
    rw [← hEq, tensorChannel_comp, hid, LinearMap.comp_id, tensorChannel_id_id]
end CondMaj
section CondMajSpecial
variable {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
theorem ConditionallyMajorizedBy.of_isCUSC [Fintype B'] [DecidableEq B']
    {𝒩 : (A × B) ⟶ₘ (A × B')} (h𝒩 : IsCUSC 𝒩) (ρ : EndMat (A × B)) :
    ConditionallyMajorizedBy (𝒩 ρ) ρ :=
  Or.inl ⟨le_rfl, LinearMap.id, 𝒩, IsIsometricChannel.id, h𝒩, (tensorChannel_id_id (𝒩 ρ)).symm⟩
theorem ConditionallyMajorizedBy.refl (ρ : EndMat (A × B)) : ConditionallyMajorizedBy ρ ρ :=
  ConditionallyMajorizedBy.of_isCUSC IsCUSC.id ρ
theorem ConditionallyMajorizedBy.tensorChannel_isometric_id [Fintype A'] [DecidableEq A']
    {𝒱 : A ⟶ₘ A'} (h𝒱 : IsIsometricChannel 𝒱) (ρ : EndMat (A × B)) :
    ConditionallyMajorizedBy (tensorChannel 𝒱 LinearMap.id ρ) ρ :=
  Or.inl ⟨h𝒱.card_le, 𝒱, LinearMap.id, h𝒱, IsCUSC.id, rfl⟩
theorem ConditionallyMajorizedBy.of_tensorChannel_isometric_id [Fintype A'] [DecidableEq A']
    {𝒱 : A ⟶ₘ A'} (h𝒱 : IsIsometricChannel 𝒱) (ρ : EndMat (A × B)) :
    ConditionallyMajorizedBy ρ (tensorChannel 𝒱 LinearMap.id ρ) :=
  Or.inr ⟨h𝒱.card_le, 𝒱, LinearMap.id, h𝒱, IsCUSC.id, rfl⟩
theorem conditionallyMajorizedBy_same_iff [Fintype B'] [DecidableEq B'] {σ : EndMat (A × B')}
    {ρ : EndMat (A × B)} : ConditionallyMajorizedBy σ ρ ↔
      ∃ 𝒩 : (A × B) ⟶ₘ (A × B'), IsCUSC 𝒩 ∧ σ = 𝒩 ρ := by
  rw [conditionallyMajorizedBy_of_card_eq_iff rfl]
  refine ⟨fun ⟨𝒱, 𝒩, h𝒱, h𝒩, hEq⟩ ↦ ?_, fun ⟨𝒩, h𝒩, hEq⟩ ↦
    ⟨LinearMap.id, 𝒩, IsIsometricChannel.id, h𝒩, by rw [tensorChannel_id_id, hEq]⟩⟩
  rcases isIsometricChannel_iff.mp h𝒱 with ⟨V, hV, rfl⟩
  have hunit : IsUnitaryChannel (isometricChannel V) := isUnitaryChannel_iff.mpr
    ⟨V, Matrix.mem_unitaryGroup_iff.mpr ((card_le_and_mul_conjTranspose_of_isometry hV).2 rfl), rfl⟩
  exact ⟨(tensorChannel (isometricChannel V) LinearMap.id).comp 𝒩,
    (isCUSC_unitary_tensorChannel hunit IsQuantumChannel.id).comp h𝒩, hEq⟩
end CondMajSpecial

/-! ### Definition 4: Axiomatic Quantum Conditional Entropy -/
section BipartiteTensor
variable {A B A' B' : Type*}
/-- Tensor product of two bipartite operators $\rho_{AB}$ and $\tau_{A'B'}$ on
`(A × A') × (B × B')`. -/
def bipartiteTensor (ρ : EndMat (A × B)) (τ : EndMat (A' × B')) : EndMat ((A × A') × (B × B')) :=
  Matrix.of fun p q ↦ ρ (p.1.1, p.2.1) (q.1.1, q.2.1) * τ (p.1.2, p.2.2) (q.1.2, q.2.2)
theorem bipartiteTensor_def (ρ : EndMat (A × B)) (τ : EndMat (A' × B')) : bipartiteTensor ρ τ =
    Matrix.of fun p q ↦
      ρ (p.1.1, p.2.1) (q.1.1, q.2.1) * τ (p.1.2, p.2.2) (q.1.2, q.2.2) := by rfl
@[simp, grind =] theorem bipartiteTensor_apply (ρ : EndMat (A × B)) (τ : EndMat (A' × B'))
    (p q : (A × A') × (B × B')) : bipartiteTensor ρ τ p q =
      ρ (p.1.1, p.2.1) (q.1.1, q.2.1) * τ (p.1.2, p.2.2) (q.1.2, q.2.2) := by rfl
theorem bipartiteTensor_eq_submatrix_kronecker (ρ : EndMat (A × B)) (τ : EndMat (A' × B')) :
    bipartiteTensor ρ τ = (ρ ⊗ₖ τ).submatrix (Equiv.prodProdProdComm A A' B B')
      (Equiv.prodProdProdComm A A' B B') := by rfl
@[simp] theorem bipartiteTensor_kronecker (ω₁ : EndMat A) (τ₁ : EndMat B) (ω₂ : EndMat A')
    (τ₂ : EndMat B') : bipartiteTensor (ω₁ ⊗ₖ τ₁) (ω₂ ⊗ₖ τ₂) = (ω₁ ⊗ₖ ω₂) ⊗ₖ (τ₁ ⊗ₖ τ₂) := by
  ext ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩
  simp only [bipartiteTensor_apply, Matrix.kroneckerMap_apply]; ring
@[simp] theorem partialTraceLeft_bipartiteTensor [Fintype A] [Fintype A'] (ρ : EndMat (A × B))
    (τ : EndMat (A' × B')) :
    (bipartiteTensor ρ τ).partialTraceLeft = ρ.partialTraceLeft ⊗ₖ τ.partialTraceLeft := by
  ext; simp only [Matrix.partialTraceLeft_apply, bipartiteTensor_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
theorem isDensityMatrix_bipartiteTensor [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    {ρ : EndMat (A × B)} {τ : EndMat (A' × B')} (hρ : ρ.IsDensityMatrix)
    (hτ : τ.IsDensityMatrix) : (bipartiteTensor ρ τ).IsDensityMatrix := by
  have hkr := isDensityMatrix_kronecker hρ hτ
  refine Matrix.isDensityMatrix_iff.mpr
    ⟨bipartiteTensor_eq_submatrix_kronecker ρ τ ▸ hkr.posSemidef.submatrix _, ?_⟩
  rw [bipartiteTensor_eq_submatrix_kronecker]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp (Equiv.prodProdProdComm A A' B B') fun x ↦ (ρ ⊗ₖ τ) x x).trans hkr.trace
end BipartiteTensor

/-- An axiomatic quantum conditional entropy $\mathbf{H}$ on finite-dimensional bipartite
quantum systems at universe `u`. -/
structure QuantumConditionalEntropy where
  /-- Conditional entropy value $\mathbf{H}(A|B)_\rho$ on bipartite system `A × B`. -/
  val : ∀ {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
    EndMat (A × B) → ℝ
  /-- Non-zero condition: $\mathbf{H}$ does not vanish identically on density matrices. -/
  exists_ne_zero : ∃ (A B : Type u) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype B)
    (_ : DecidableEq B) (ρ : EndMat (A × B)), ρ.IsDensityMatrix ∧ val ρ ≠ 0
  /-- Monotonicity under quantum conditional majorization. -/
  mono : ∀ {A B A' B' : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] {ρ : EndMat (A × B)}
    {σ : EndMat (A' × B')},
    ρ.IsDensityMatrix → σ.IsDensityMatrix → ConditionallyMajorizedBy σ ρ → val ρ ≤ val σ
  /-- Additivity on tensor products of bipartite states. -/
  add_tensor : ∀ {A B A' B' : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] {ρ : EndMat (A × B)}
    {τ : EndMat (A' × B')},
    ρ.IsDensityMatrix → τ.IsDensityMatrix → val (bipartiteTensor ρ τ) = val ρ + val τ

private def equivIsoMatrix {S T : Type*} [DecidableEq T] (e : S ≃ T) : Mat T S :=
  Matrix.of fun t s ↦ if e s = t then 1 else 0
private lemma equivIsoMatrix_conjTranspose_mul_self {S T : Type*} [DecidableEq S] [Fintype T]
    [DecidableEq T] (e : S ≃ T) : (equivIsoMatrix e)ᴴ * equivIsoMatrix e = 1 := by
  ext s₁ s₂; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e s₁)
    (fun _ _ ht ↦ by simp [equivIsoMatrix, ht.symm]) (by simp)]
  by_cases h : s₁ = s₂ <;> simp [equivIsoMatrix, h, eq_comm]
private lemma isometricChannel_equivIsoMatrix_single {S T : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq T] (e : S ≃ T) (s₁ s₂ : S) : isometricChannel (equivIsoMatrix e)
      (Matrix.single s₁ s₂ 1) = Matrix.single (e s₁) (e s₂) 1 := by
  ext t₁ t₂; rw [isometricChannel_apply, Matrix.mul_apply, Finset.sum_eq_single s₂
    (fun _ _ hs ↦ by simp [Matrix.mul_apply, hs.symm]) (by simp), Matrix.mul_apply,
    Finset.sum_eq_single s₁ (fun _ _ hs ↦ by simp [hs.symm]) (by simp)]
  simp only [equivIsoMatrix, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases h1 : t₁ = e s₁ <;> by_cases h2 : t₂ = e s₂ <;> simp [h1, h2, eq_comm]

namespace QuantumConditionalEntropy
/-- Positive scalar multiple $\alpha \mathbf{H}$ ($\alpha > 0$) of a conditional entropy. -/
def smulPos {α : ℝ} (hα : 0 < α) (H : QuantumConditionalEntropy.{u}) :
    QuantumConditionalEntropy.{u} where
  val ρ := α * H.val ρ
  exists_ne_zero := by
    obtain ⟨A, B, hFA, hDA, hFB, hDB, ρ, hρ, hne⟩ := H.exists_ne_zero
    exact ⟨A, B, hFA, hDA, hFB, hDB, ρ, hρ, mul_ne_zero hα.ne' hne⟩
  mono hρ hσ hmaj := mul_le_mul_of_nonneg_left (H.mono hρ hσ hmaj) hα.le
  add_tensor hρ hτ := by rw [H.add_tensor hρ hτ, mul_add]
@[simp, grind =] theorem smulPos_val {α : ℝ} (hα : 0 < α) (H : QuantumConditionalEntropy.{u})
    {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (ρ : EndMat (A × B)) :
    (H.smulPos hα).val ρ = α * H.val ρ := by rfl
theorem map_tensorChannel_isometric_id (H : QuantumConditionalEntropy.{u}) {A B A' : Type u}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A'] [DecidableEq A']
    {𝒱 : A ⟶ₘ A'} (h𝒱 : IsIsometricChannel 𝒱) {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix) :
    H.val (tensorChannel 𝒱 LinearMap.id ρ) = H.val ρ := by
  have hσ := (h𝒱.isQuantumChannel.tensorChannel IsQuantumChannel.id).isDensityMatrix hρ
  exact le_antisymm
    (H.mono hσ hρ (ConditionallyMajorizedBy.of_tensorChannel_isometric_id h𝒱 ρ))
    (H.mono hρ hσ (ConditionallyMajorizedBy.tensorChannel_isometric_id h𝒱 ρ))
theorem map_submatrix_prodCongr (H : QuantumConditionalEntropy.{u}) {A B A' B' : Type u}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A'] [DecidableEq A']
    [Fintype B'] [DecidableEq B'] (eA : A ≃ A') (eB : B ≃ B') {ρ : EndMat (A × B)}
    (hρ : ρ.IsDensityMatrix) :
    H.val (ρ.submatrix (eA.prodCongr eB).symm (eA.prodCongr eB).symm) = H.val ρ := by
  let V_A := equivIsoMatrix eA; let V_B := equivIsoMatrix eB
  have hVA : V_Aᴴ * V_A = 1 := equivIsoMatrix_conjTranspose_mul_self eA
  have hVB : V_Bᴴ * V_B = 1 := equivIsoMatrix_conjTranspose_mul_self eB
  have hVB_adj : V_B * V_Bᴴ = 1 := by
    have hs : V_Bᴴ = equivIsoMatrix eB.symm := by
      ext; simp [V_B, equivIsoMatrix, Equiv.eq_symm_apply, eq_comm]
    have hsym := equivIsoMatrix_conjTranspose_mul_self eB.symm
    rwa [← hs, Matrix.conjTranspose_conjTranspose] at hsym
  let subMap : (A × B) ⟶ₘ (A' × B') :=
    { toFun X := X.submatrix (eA.prodCongr eB).symm (eA.prodCongr eB).symm
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hsub : ρ.submatrix (eA.prodCongr eB).symm (eA.prodCongr eB).symm =
      tensorChannel (isometricChannel V_A) LinearMap.id
        (tensorChannel LinearMap.id (isometricChannel V_B) ρ) := by
    rw [tensorChannel_comp, LinearMap.comp_id, LinearMap.id_comp]
    refine linearMap_ext_single (L₁ := subMap) (fun _ _ ↦ ?_) ρ; ext ⟨_, _⟩ ⟨_, _⟩
    simp only [subMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, tensorChannel_single, V_A, V_B,
      isometricChannel_equivIsoMatrix_single, Matrix.kroneckerMap_apply, Matrix.single_apply,
      Prod.ext_iff, Equiv.eq_symm_apply]; split_ifs <;> first | tauto | ring
  let ρ₁ : EndMat (A × B') := tensorChannel LinearMap.id (isometricChannel V_B) ρ
  have hρ₁ : ρ₁.IsDensityMatrix :=
    (IsQuantumChannel.id.tensorChannel (isQuantumChannel_isometricChannel hVB)).isDensityMatrix hρ
  rw [hsub, H.map_tensorChannel_isometric_id (isIsometricChannel_iff.mpr ⟨V_A, hVA, rfl⟩) hρ₁]
  have hcusc₁ := isCUSC_id_tensorChannel (A := A) (isQuantumChannel_isometricChannel hVB)
  have hcusc₂ := isCUSC_id_tensorChannel (A := A)
    (isQuantumChannel_isometricChannel (V := V_Bᴴ) (by simpa using hVB_adj))
  have hinv : tensorChannel (LinearMap.id : A ⟶ₘ A) (isometricChannel V_Bᴴ) ρ₁ = ρ := by
    dsimp only [ρ₁]; rw [tensorChannel_comp, LinearMap.comp_id]
    have hid : (isometricChannel V_Bᴴ).comp (isometricChannel V_B) = LinearMap.id :=
      LinearMap.ext fun Y ↦ by
        rw [LinearMap.comp_apply, LinearMap.id_apply, isometricChannel_apply,
          isometricChannel_apply, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc V_Bᴴ,
          Matrix.mul_assoc (V_B * Y), hVB, Matrix.mul_one, ← Matrix.mul_assoc, hVB, Matrix.one_mul]
    rw [hid, tensorChannel_id_id]
  exact le_antisymm
    (H.mono hρ₁ hρ (hinv ▸ ConditionallyMajorizedBy.of_isCUSC hcusc₂ ρ₁))
    (H.mono hρ hρ₁ (ConditionallyMajorizedBy.of_isCUSC hcusc₁ ρ))
/-- Single-system quantum entropy $\mathbf{H}(A)_\omega = \mathbf{H}(A|1)_{\omega \otimes 1}$. -/
def entropy (H : QuantumConditionalEntropy.{u}) {A : Type u} [Fintype A] [DecidableEq A]
    (ω : EndMat A) : ℝ := H.val (ω ⊗ₖ (1 : EndMat PUnit.{u + 1}))
theorem entropy_def (H : QuantumConditionalEntropy.{u}) {A : Type u} [Fintype A] [DecidableEq A]
    (ω : EndMat A) : H.entropy ω = H.val (ω ⊗ₖ (1 : EndMat PUnit.{u + 1})) := by rfl
theorem val_eq_entropy_partialTraceRight_of_unique (H : QuantumConditionalEntropy.{u})
    {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Unique B]
    {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix) : H.val ρ = H.entropy ρ.partialTraceRight := by
  let eB : B ≃ PUnit.{u + 1} :=
    { toFun _ := PUnit.unit, invFun _ := default,
      left_inv _ := Subsingleton.elim _ _, right_inv _ := Subsingleton.elim _ _ }
  have hEq : ρ.submatrix ((Equiv.refl A).prodCongr eB).symm ((Equiv.refl A).prodCongr eB).symm =
      ρ.partialTraceRight ⊗ₖ (1 : EndMat PUnit.{u + 1}) := by
    ext ⟨_, u₁⟩ ⟨_, u₂⟩; have hu : u₁ = u₂ := Subsingleton.elim u₁ u₂; subst hu
    simp [Matrix.partialTraceRight_apply, eB]
  rw [entropy_def, ← hEq, H.map_submatrix_prodCongr (Equiv.refl A) eB hρ]
theorem val_eq_entropy_partialTraceRight_of_card_eq_one (H : QuantumConditionalEntropy.{u})
    {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (hB : Fintype.card B = 1) {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix) :
    H.val ρ = H.entropy ρ.partialTraceRight := by
  obtain ⟨b₀, hb₀⟩ := Fintype.card_eq_one_iff.mp hB
  let _ : Unique B := ⟨⟨b₀⟩, hb₀⟩; exact H.val_eq_entropy_partialTraceRight_of_unique hρ
/-- Normalization condition on $\mathbf{H}$: the conditional entropy of a maximally mixed single
qubit equals `1`. -/
def IsNormalized (H : QuantumConditionalEntropy.{u}) : Prop :=
  H.val (maxMixedState (ULift.{u} (Fin 2)) ⊗ₖ (1 : EndMat PUnit.{u + 1})) = 1
theorem isNormalized_def (H : QuantumConditionalEntropy.{u}) : H.IsNormalized =
    (H.val (maxMixedState (ULift.{u} (Fin 2)) ⊗ₖ (1 : EndMat PUnit.{u + 1})) = 1) := by rfl
theorem isNormalized_iff (H : QuantumConditionalEntropy.{u}) : H.IsNormalized ↔
    H.val (maxMixedState (ULift.{u} (Fin 2)) ⊗ₖ (1 : EndMat PUnit.{u + 1})) = 1 := by rfl
theorem isNormalized_iff_entropy (H : QuantumConditionalEntropy.{u}) :
    H.IsNormalized ↔ H.entropy (maxMixedState (ULift.{u} (Fin 2))) = 1 := by rfl
theorem isNormalized_iff_of_card_eq (H : QuantumConditionalEntropy.{u}) {A B : Type u}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (hA : Fintype.card A = 2)
    (hB : Fintype.card B = 1) :
    H.IsNormalized ↔ H.val (maxMixedState A ⊗ₖ maxMixedState B) = 1 := by
  let eA : ULift.{u} (Fin 2) ≃ A := Fintype.equivOfCardEq (by simp [hA])
  let eB : PUnit.{u + 1} ≃ B := Fintype.equivOfCardEq (by simp [hB])
  have hsub : (maxMixedState (ULift.{u} (Fin 2)) ⊗ₖ (1 : EndMat PUnit.{u + 1})).submatrix
        (eA.prodCongr eB).symm (eA.prodCongr eB).symm = maxMixedState A ⊗ₖ maxMixedState B := by
    ext ⟨_, b₁⟩ ⟨_, b₂⟩; have hb : b₁ = b₂ := Fintype.card_le_one_iff.mp hB.le b₁ b₂; subst hb
    simp [Matrix.submatrix_apply, maxMixedState_apply,
      Subsingleton.elim (eB.symm b₁) PUnit.unit, hA, hB]
  have hd : (maxMixedState (ULift.{u} (Fin 2)) ⊗ₖ (1 : EndMat PUnit.{u + 1})).IsDensityMatrix := by
    have h1 : (1 : EndMat PUnit.{u + 1}) = maxMixedState PUnit.{u + 1} := by
      ext ⟨⟩ ⟨⟩; simp [maxMixedState_apply]
    exact h1 ▸ isDensityMatrix_kronecker (isDensityMatrix_maxMixedState _)
      (isDensityMatrix_maxMixedState _)
  rw [isNormalized_iff, ← H.map_submatrix_prodCongr eA eB hd, hsub]
end QuantumConditionalEntropy

end Papers.arxiv_2110_15330
