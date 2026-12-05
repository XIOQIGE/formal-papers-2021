module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Peltre, "Belief Propagation as
   Diffusion", arXiv:2107.12230v1, https://arxiv.org/abs/2107.12230, DOI:
   https://doi.org/10.1007/978-3-030-80209-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12230.Hypergraph

/-!
# Beliefs, Marginal Consistency, and the Homological Cochain Complex

Section 2 and the general complex constructions of Section 3 of *Belief Propagation as Diffusion*
(`arXiv:2107.12230v1`, Olivier Peltre): belief collections $\Delta_0$, consistent beliefs $\Gamma$
and their convexity, $n$-chains and $n$-cochains $A_n$, degree-$0$ and degree-$1$ identifications,
the differential $d : A_n^* \to A_{n+1}^*$ ($d^2 = 0$) and degree-$0$ specialization $d_0 : A_0^*
\to A_1^*$, and the adjoint divergence / codifferential $\delta = d^* : A_{n+1} \to A_n$
($\delta^2 = 0$) with uniqueness by duality.

## Main declarations

- `Papers.arxiv_2107_12230.IsBelief`, `IsConsistentBelief`, `convex_isBelief`,
  `convex_isConsistentBelief`, `marginalFamilyGlobal`: local belief collections $\Delta_0$,
  convex marginal consistency manifold $\Gamma \subseteq \Delta_0$, and global-to-local
  marginalization $\Sigma_\Omega : A_\Omega^* \to A_0^*$.
- `Papers.arxiv_2107_12230.Chain`, `Cochain`, `Chain1`, `Cochain1`, `chain0Equiv`,
  `cochain0EquivPotential0`, `chain1EquivChain`, `cochain1EquivCochain`: strict chains
  $\alpha_0 \supset \dots \supset \alpha_n$ in $K$, $n$-cochains / $n$-densities $A_n = A_n^*$,
  and degree-$0/1$ identifications.
- `Papers.arxiv_2107_12230.diff`, `diff_diff`, `diff0`, `diff_zero_eq_diff0`,
  `diff0_eq_zero_iff`, `isConsistentBelief_iff_diff0_eq_zero`: general cochain differential $d$,
  $d^2 = 0$, degree-$0$ specialization $d_0(\lambda)_{\alpha\beta} = \lambda_\beta -
  \Sigma^{\beta\alpha} \lambda_\alpha$, and characterization $\Gamma = \ker d_0 \cap \Delta_0$.
- `Papers.arxiv_2107_12230.bracket`, `div`, `bracket_div_eq_bracket_diff`,
  `div_unique_of_bracket`, `div_div`: general duality pairing, codifferential $\delta = d^*$
  uniquely characterized by duality, and $\delta^2 = 0$.

## Source correspondence

- Section 2 (`main.tex`, lines 186–288):
  - Beliefs, convexity & consistency (lines 201–245, 275): `IsBelief`, `IsConsistentBelief`,
    `convex_isBelief`, `convex_isConsistentBelief`, `marginalFamilyGlobal`,
    `marginalFamilyGlobal_isBelief`, `marginalFamilyGlobal_isConsistent`.
  - $n$-densities & differential (lines 246–274): `Chain`, `Cochain`, `Chain1`, `Cochain1`,
    `chain0Equiv`, `cochain0EquivPotential0`, `chain1EquivChain`, `cochain1EquivCochain`, `diff`,
    `diff_diff`, `diff0`, `diff_zero_eq_diff0`, `isConsistentBelief_iff_diff0_eq_zero`.
- Section 3 (`main.tex`, lines 315–320): `bracket`, `div`,
  `bracket_div_eq_bracket_diff`, `div_unique_of_bracket`, `div_div`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2107_12230

/-! ### 1. Beliefs and Marginal Consistency ($\Delta_0$ and $\Gamma$) -/

section Beliefs

variable {Ω : Type*}

/-- A collection of local observables `q : Potential0 K E` is a *belief* ($\Delta_0 =
\prod_{\alpha \in K} \Delta_\alpha$) if every component `q α` is a probability
distribution on `Microstate E α`. -/
def IsBelief (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (q : Potential0 K E) : Prop := by
  classical
  let _ : ∀ α : K, Fintype (Microstate E α.1) := fun _ ↦ Pi.instFintype
  exact ∀ α : K, ProbabilityTheory.IsProbDist (q α)

/-- Definitional unfolding of `IsBelief`. -/
lemma isBelief_def (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    [instF : ∀ α : K, Fintype (Microstate E α.1)] (q : Potential0 K E) :
    IsBelief K E q = ∀ α : K, ProbabilityTheory.IsProbDist (q α) := by
  classical
  dsimp [IsBelief]
  refine congrArg (fun p : K → Prop ↦ ∀ α, p α) (funext fun α ↦ propext ?_)
  have hs : @Finset.sum _ ℝ _ (@Finset.univ _ Pi.instFintype) (q α) =
      @Finset.sum _ ℝ _ (@Finset.univ _ (instF α)) (q α) :=
    @Fintype.sum_equiv _ _ ℝ Pi.instFintype (instF α) _ (Equiv.refl _) _ _ fun _ ↦ rfl
  simp only [ProbabilityTheory.isProbDist_iff]
  constructor <;> rintro ⟨hn, hsum⟩ <;> exact ⟨hn, by simpa [hs] using hsum⟩

/-- Characterization of `IsBelief` when `[∀ α : K, Fintype (Microstate E α.1)]` is
given. -/
@[simp, grind =]
lemma isBelief_iff (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    [∀ α : K, Fintype (Microstate E α.1)] {q : Potential0 K E} :
    IsBelief K E q ↔ ∀ α : K, ProbabilityTheory.IsProbDist (q α) := by
  rw [isBelief_def]

/-- A belief collection `q : Potential0 K E` is *consistent* ($\Gamma \subseteq \Delta_0$)
if `q ∈ Δ_0` and `q β = marginal hβα (q α)` for all `β ⊆ α` in `K`. -/
def IsConsistentBelief (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (q : Potential0 K E) : Prop :=
  IsBelief K E q ∧ ∀ ⦃α β : K⦄ (hβα : β.1 ⊆ α.1), q β = marginal hβα (q α)

/-- Definitional unfolding of `IsConsistentBelief`. -/
lemma isConsistentBelief_def (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (q : Potential0 K E) :
    IsConsistentBelief K E q =
      (IsBelief K E q ∧ ∀ ⦃α β : K⦄ (hβα : β.1 ⊆ α.1), q β = marginal hβα (q α)) := rfl

/-- Characterization of `IsConsistentBelief`. -/
@[simp, grind =]
lemma isConsistentBelief_iff (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    {q : Potential0 K E} :
    IsConsistentBelief K E q ↔
      IsBelief K E q ∧ ∀ ⦃α β : K⦄ (hβα : β.1 ⊆ α.1), q β = marginal hβα (q α) := Iff.rfl

/-- Global-to-local marginalization $\Sigma_\Omega : A_\Omega^* \to A_0^*$ assigning
$\alpha \mapsto \Sigma^{\alpha\Omega} \mu$. -/
noncomputable def marginalFamilyGlobal [Finite Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] : GlobalObservable E →ₗ[ℝ] Potential0 K E where
  toFun μ α := marginalGlobal α.1 μ
  map_add' _ _ := by ext α x; simp
  map_smul' _ _ := by ext α x; simp

/-- Pointwise evaluation of `marginalFamilyGlobal`. -/
@[simp, grind =]
lemma marginalFamilyGlobal_apply [Finite Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (μ : GlobalObservable E) (α : K) :
    marginalFamilyGlobal K E μ α = marginalGlobal α.1 μ := rfl

/-- True marginals of a global probability distribution belong to $\Delta_0$. -/
lemma marginalFamilyGlobal_isBelief [Finite Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [Fintype (GlobalMicrostate E)] {p : GlobalObservable E}
    (hp : ProbabilityTheory.IsProbDist p) :
    IsBelief K E (marginalFamilyGlobal K E p) := by
  classical
  let _ : ∀ α : K, Fintype (Microstate E α.1) := fun _ ↦ Pi.instFintype
  rw [isBelief_iff]
  intro α
  exact marginalGlobal_isProbDist α.1 hp

/-- True marginals of a global probability distribution are consistent (`∈ Γ`). -/
lemma marginalFamilyGlobal_isConsistent [Finite Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [Fintype (GlobalMicrostate E)] {p : GlobalObservable E}
    (hp : ProbabilityTheory.IsProbDist p) :
    IsConsistentBelief K E (marginalFamilyGlobal K E p) :=
  ⟨marginalFamilyGlobal_isBelief K E hp, fun _ _ hβα ↦ (marginal_marginalGlobal hβα p).symm⟩

end Beliefs

/-! ### 2. Chains, Densities, Cochains, and Differential ($A_n^*$, $A_n$, $d$) -/

section ChainsAndDifferential

variable {Ω : Type*}

/-- Strictly decreasing $n$-chains $\alpha_0 \supset \alpha_1 \supset \dots \supset
\alpha_n$ in `K`. -/
def Chain (K : Finset (Finset Ω)) (n : ℕ) : Type _ :=
  {c : Fin (n + 1) → K // ∀ i : Fin n, (c i.succ).1 ⊂ (c i.castSucc).1}

/-- Finite instance on `Chain K n` whenever `K` has decidable equality. -/
instance instFintypeChain [DecidableEq Ω] (K : Finset (Finset Ω)) (n : ℕ) :
    Fintype (Chain K n) := by
  unfold Chain
  infer_instance

/-- Equality extensionality on `Chain K n`. -/
@[ext]
lemma Chain.ext {K : Finset (Finset Ω)} {n : ℕ} {c₁ c₂ : Chain K n}
    (h : ∀ i, c₁.1 i = c₂.1 i) : c₁ = c₂ :=
  Subtype.ext (funext h)

/-- Strict monotonicity along indices of a chain: `i < j → (c.1 j).1 ⊂ (c.1 i).1`. -/
lemma chain_strictAnti {K : Finset (Finset Ω)} {n : ℕ} (c : Chain K n)
    {i j : Fin (n + 1)} (hij : i < j) : (c.1 j).1 ⊂ (c.1 i).1 := by
  have hd : ∃ d : ℕ, i.1 + d + 1 = j.1 := ⟨j.1 - i.1 - 1, by omega⟩
  obtain ⟨d, hd⟩ := hd
  induction d generalizing j with
  | zero =>
    have hval : j.1 = i.1 + 1 := by omega
    have hi_lt : i.1 < n := by omega
    have hj_eq : j = (⟨i.1, hi_lt⟩ : Fin n).succ := Fin.ext (by simp [Fin.succ, hval])
    rw [hj_eq]
    simpa [Fin.castSucc] using c.2 ⟨i.1, hi_lt⟩
  | succ d ih =>
    have hk_lt : i.1 + d + 1 < n + 1 := by omega
    let k : Fin (n + 1) := ⟨i.1 + d + 1, hk_lt⟩
    have hkn : k.1 < n := by
      change i.1 + d + 1 < n
      omega
    have hj_eq : j = (⟨k.1, hkn⟩ : Fin n).succ := by
      apply Fin.ext
      change j.1 = k.1 + 1
      change j.1 = (i.1 + d + 1) + 1
      omega
    have hik : (c.1 k).1 ⊂ (c.1 i).1 := ih (Fin.mk_lt_mk.mpr (by omega)) rfl
    have hkj_sub : (c.1 j).1 ⊂ (c.1 k).1 := by
      rw [hj_eq]
      simpa [Fin.castSucc, k] using c.2 ⟨k.1, hkn⟩
    exact hkj_sub.trans hik

/-- Antitonicity along indices of a chain: `i ≤ j → (c.1 j).1 ⊆ (c.1 i).1`. -/
lemma chain_antitone {K : Finset (Finset Ω)} {n : ℕ} (c : Chain K n)
    {i j : Fin (n + 1)} (hij : i ≤ j) : (c.1 j).1 ⊆ (c.1 i).1 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact Finset.Subset.rfl
  · exact (chain_strictAnti c hlt).subset

/-- The $i$-th simplicial face map deleting vertex `i` from an `(n + 1)`-chain. -/
def Chain.face {K : Finset (Finset Ω)} {n : ℕ} (c : Chain K (n + 1)) (i : Fin (n + 2)) :
    Chain K n where
  val := c.1 ∘ i.succAbove
  property j :=
    chain_strictAnti c (Fin.strictMono_succAbove i (Fin.castSucc_lt_succ (i := j)))

/-- Evaluation of `Chain.face` at index `k`. -/
@[simp]
lemma Chain.face_apply {K : Finset (Finset Ω)} {n : ℕ} (c : Chain K (n + 1))
    (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (c.face i).1 k = c.1 (i.succAbove k) := rfl

/-- The last face of `c` is contained in the last face of `c.face i`. -/
lemma chain_face_last_subset {K : Finset (Finset Ω)} {n : ℕ} (c : Chain K (n + 1))
    (i : Fin (n + 2)) :
    (c.1 (Fin.last (n + 1))).1 ⊆ ((c.face i).1 (Fin.last n)).1 :=
  chain_antitone c (Fin.le_last _)

private lemma succAbove_comp_succAbove_lt {n : ℕ} {i j : Fin (n + 3)} (hij : i < j)
    (m : Fin (n + 1)) :
    i.succAbove ((j.pred (Fin.ne_zero_of_lt hij)).succAbove m) =
      j.succAbove ((i.castPred (Fin.ne_last_of_lt hij)).succAbove m) := by
  dsimp [Fin.succAbove]
  have hij_val : i.1 < j.1 := hij
  rcases lt_or_ge m.castSucc (j.pred (Fin.ne_zero_of_lt hij)) with hm1 | hm1 <;>
    rcases lt_or_ge m.castSucc (i.castPred (Fin.ne_last_of_lt hij)) with hm2 | hm2
  · have hm1' : m.1 < j.1 - 1 := by simpa [Fin.lt_def, Fin.val_pred] using hm1
    have hm2' : m.1 < i.1 := by simpa [Fin.lt_def, Fin.coe_castPred] using hm2
    have hlt1 : m.castSucc.castSucc < i := by simpa [Fin.lt_def] using hm2'
    have hlt2 : m.castSucc.castSucc < j := by simpa [Fin.lt_def] using hm2'.trans hij_val
    simp [hm1, hm2, hlt1, hlt2]
  · have hm1' : m.1 < j.1 - 1 := by simpa [Fin.lt_def, Fin.val_pred] using hm1
    have hm2' : i.1 ≤ m.1 := by simpa [Fin.le_def, Fin.coe_castPred] using hm2
    have hnot1 : ¬ m.castSucc.castSucc < i := by simp [Fin.lt_def]; omega
    have hlt2 : m.castSucc.succ < j := by simp [Fin.lt_def]; omega
    simp [hm1, not_lt_of_ge hm2, hnot1, hlt2]
  · have hm1' : j.1 - 1 ≤ m.1 := by simpa [Fin.le_def, Fin.val_pred] using hm1
    have hm2' : m.1 < i.1 := by simpa [Fin.lt_def, Fin.coe_castPred] using hm2
    omega
  · have hm1' : j.1 - 1 ≤ m.1 := by simpa [Fin.le_def, Fin.val_pred] using hm1
    have hm2' : i.1 ≤ m.1 := by simpa [Fin.le_def, Fin.coe_castPred] using hm2
    have hnot1 : ¬ m.castSucc.succ < i := by simp [Fin.lt_def]; omega
    have hnot2 : ¬ m.castSucc.succ < j := by simp [Fin.lt_def]; omega
    simp [not_lt_of_ge hm1, not_lt_of_ge hm2, hnot1, hnot2]

/-- Simplicial face commutation `(c.face i).face (j - 1) = (c.face j).face i` for
`i < j`. -/
lemma chain_face_face {K : Finset (Finset Ω)} {n : ℕ} (c : Chain K (n + 2))
    {i j : Fin (n + 3)} (hij : i < j) :
    (c.face i).face (j.pred (Fin.ne_zero_of_lt hij)) =
      (c.face j).face (i.castPred (Fin.ne_last_of_lt hij)) := by
  ext m : 1
  simp only [Chain.face_apply]
  exact congrArg c.1 (succAbove_comp_succAbove_lt hij m)

/-- Space of $n$-densities / $n$-cochains $A_n^* = A_n = \prod_{\alpha_0 \supset \dots
\supset \alpha_n} A_{\alpha_n}$. -/
abbrev Cochain (K : Finset (Finset Ω)) (E : Ω → Type*) (n : ℕ) : Type _ :=
  ∀ c : Chain K n, Observable E (c.1 (Fin.last n)).1

/-- Ordered strict $1$-chains $(\alpha, \beta) \in K \times K$ with $\beta \subset \alpha$. -/
abbrev Chain1 (K : Finset (Finset Ω)) : Type _ :=
  {p : K × K // p.2.1 ⊂ p.1.1}

/-- Space $A_1^* = A_1 = \prod_{\alpha \supset \beta} A_\beta$ of $1$-densities and heat
fluxes. -/
abbrev Cochain1 (K : Finset (Finset Ω)) (E : Ω → Type*) : Type _ :=
  ∀ p : Chain1 K, Observable E p.1.2.1

/-- Canonical equivalence between `Chain1 K` and `Chain K 1`. -/
def chain1EquivChain (K : Finset (Finset Ω)) : Chain1 K ≃ Chain K 1 where
  toFun p :=
    ⟨![p.1.1, p.1.2], fun i ↦ by
      fin_cases i
      exact p.2⟩
  invFun c := ⟨(c.1 0, c.1 1), c.2 0⟩
  left_inv _ := rfl
  right_inv c := by
    ext i
    fin_cases i <;> rfl

/-- Evaluation of `chain1EquivChain` at index `1 = Fin.last 1`. -/
@[simp]
lemma chain1EquivChain_last (K : Finset (Finset Ω)) (p : Chain1 K) :
    ((chain1EquivChain K p).1 (Fin.last 1)).1 = p.1.2.1 := rfl

private lemma cochain_apply_congr {K : Finset (Finset Ω)} {E : Ω → Type*} {n : ℕ}
    (ψ : Cochain K E n) {c₁ c₂ : Chain K n} (hc : c₁ = c₂)
    {x₁ : Microstate E (c₁.1 (Fin.last n)).1} {x₂ : Microstate E (c₂.1 (Fin.last n)).1}
    (hx : HEq x₁ x₂) :
    ψ c₁ x₁ = ψ c₂ x₂ := by
  subst hc
  cases hx
  rfl

private lemma cochain1EquivCochain_right_inv {K : Finset (Finset Ω)} {E : Ω → Type*}
    (ψ : Cochain K E 1) (c : Chain K 1) (x : Microstate E (c.1 (Fin.last 1)).1) :
    ψ (chain1EquivChain K ((chain1EquivChain K).symm c)) x = ψ c x := by
  have h : chain1EquivChain K ((chain1EquivChain K).symm c) = c :=
    (chain1EquivChain K).apply_symm_apply c
  exact cochain_apply_congr ψ h HEq.rfl

/-- Linear equivalence between `Cochain1 K E` and `Cochain K E 1`. -/
def cochain1EquivCochain (K : Finset (Finset Ω)) (E : Ω → Type*) :
    Cochain1 K E ≃ₗ[ℝ] Cochain K E 1 where
  toFun φ c := φ ((chain1EquivChain K).symm c)
  invFun ψ p := ψ (chain1EquivChain K p)
  left_inv _ := rfl
  right_inv ψ := by
    ext c x
    exact cochain1EquivCochain_right_inv ψ c x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Degree-$n$ differential $d : A_n^* \to A_{n+1}^*$ on the simplicial chain complex
$(A_\bullet^*, d)$. -/
noncomputable def diff (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] (n : ℕ) :
    Cochain K E n →ₗ[ℝ] Cochain K E (n + 1) where
  toFun η c :=
    ∑ i : Fin (n + 2), (-1 : ℝ) ^ i.1 • marginal (chain_face_last_subset c i) (η (c.face i))
  map_add' η₁ η₂ := by
    ext c x
    simp only [Pi.add_apply, Finset.sum_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r η := by
    ext c x
    simp only [Pi.smul_apply, Finset.sum_apply, RingHom.id_apply, map_smul, smul_comm r,
      Finset.smul_sum]

/-- Pointwise evaluation of `diff`. -/
@[simp]
lemma diff_apply (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] (n : ℕ)
    (η : Cochain K E n) (c : Chain K (n + 1)) :
    diff K E n η c =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ i.1 • marginal (chain_face_last_subset c i) (η (c.face i)) :=
  rfl

private lemma sum_fin_prod_split {n : ℕ} {M : Type*} [AddCommGroup M]
    (f : Fin (n + 3) → Fin (n + 2) → M) :
    (∑ i : Fin (n + 3), ∑ j : Fin (n + 2), f i j) =
      ∑ p : {p : Fin (n + 3) × Fin (n + 3) // p.1 < p.2},
        (f p.1.1 (p.1.2.pred (Fin.ne_zero_of_lt p.2)) +
         f p.1.2 (p.1.1.castPred (Fin.ne_last_of_lt p.2))) := by
  let P := {p : Fin (n + 3) × Fin (n + 3) // p.1 < p.2}
  let toSum : Fin (n + 3) × Fin (n + 2) → P ⊕ P := fun (i, j) ↦
    if h : i ≤ j.castSucc then
      Sum.inl ⟨(i, j.succ), lt_of_le_of_lt h (Fin.castSucc_lt_succ (i := j))⟩
    else
      Sum.inr ⟨(j.castSucc, i), lt_of_not_ge h⟩
  let e : Fin (n + 3) × Fin (n + 2) ≃ P ⊕ P :=
    { toFun := toSum
      invFun := Sum.elim
        (fun p ↦ (p.1.1, p.1.2.pred (Fin.ne_zero_of_lt p.2)))
        (fun p ↦ (p.1.2, p.1.1.castPred (Fin.ne_last_of_lt p.2)))
      left_inv := fun (i, j) ↦ by
        dsimp only [toSum]
        split_ifs with h
        · ext <;> simp
        · ext <;> simp
      right_inv := fun x ↦ by
        rcases x with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
        · dsimp only [toSum]
          have h : a ≤ (b.pred (Fin.ne_zero_of_lt hab)).castSucc := by
            change a.1 ≤ (b.pred (Fin.ne_zero_of_lt hab)).1
            simp only [Fin.val_pred]
            exact Nat.le_sub_one_of_lt hab
          change toSum (a, b.pred (Fin.ne_zero_of_lt hab)) = Sum.inl ⟨(a, b), hab⟩
          dsimp only [toSum]
          rw [dite_eq_left h]
          congr 1
          ext <;> simp [Fin.succ_pred]
        · dsimp only [toSum]
          have hnot : ¬ b ≤ (a.castPred (Fin.ne_last_of_lt hab)).castSucc := by
            change ¬ b.1 ≤ a.1
            exact not_le_of_gt hab
          change toSum (b, a.castPred (Fin.ne_last_of_lt hab)) = Sum.inr ⟨(a, b), hab⟩
          dsimp only [toSum]
          rw [dite_eq_right hnot]
          congr 1 }
  have hprod : (∑ i : Fin (n + 3), ∑ j : Fin (n + 2), f i j) =
      ∑ x : Fin (n + 3) × Fin (n + 2), Function.uncurry f x :=
    (Fintype.sum_prod_type (Function.uncurry f)).symm
  let g : P ⊕ P → M := Sum.elim
    (fun p ↦ f p.1.1 (p.1.2.pred (Fin.ne_zero_of_lt p.2)))
    (fun p ↦ f p.1.2 (p.1.1.castPred (Fin.ne_last_of_lt p.2)))
  have hcompat : ∀ x : Fin (n + 3) × Fin (n + 2), Function.uncurry f x = g (e x) := by
    rintro ⟨i, j⟩
    change f i j = g (toSum (i, j))
    dsimp only [toSum, g]
    split_ifs <;> rfl
  rw [hprod]
  simp_rw [hcompat]
  rw [Fintype.sum_equiv e _ g (fun _ ↦ rfl), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

private lemma marginal_cochain_congr {K : Finset (Finset Ω)} {E : Ω → Type*}
    [∀ i, Fintype (E i)] {n : ℕ} (η : Cochain K E n) (S : Finset Ω)
    {d₁ d₂ : Chain K n} (hd : d₁ = d₂) (h₁ : S ⊆ (d₁.1 (Fin.last n)).1)
    (h₂ : S ⊆ (d₂.1 (Fin.last n)).1) :
    marginal h₁ (η d₁) = marginal h₂ (η d₂) := by
  subst hd
  rfl

private lemma chain_face_face_last_subset {K : Finset (Finset Ω)} {n : ℕ} (c : Chain K (n + 2))
    (i : Fin (n + 3)) (j : Fin (n + 2)) :
    (c.1 (Fin.last (n + 2))).1 ⊆ (((c.face i).face j).1 (Fin.last n)).1 :=
  (chain_face_last_subset c i).trans (chain_face_last_subset (c.face i) j)

/-- Cochain complex identity $d^2 = 0$: `diff K E (n + 1) (diff K E n η) = 0`. -/
lemma diff_diff (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] (n : ℕ)
    (η : Cochain K E n) :
    diff K E (n + 1) (diff K E n η) = 0 := by
  ext c x
  simp only [diff_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    map_sum, map_smul, Finset.mul_sum]
  let term : Fin (n + 3) → Fin (n + 2) → ℝ := fun i j ↦
    (-1 : ℝ) ^ (i.1 + j.1) *
      marginal (chain_face_face_last_subset c i j) (η ((c.face i).face j)) x
  have hrew :
      (∑ i : Fin (n + 3), ∑ j : Fin (n + 2),
        (-1 : ℝ) ^ i.1 * ((-1 : ℝ) ^ j.1 *
          marginal (chain_face_last_subset c i)
            (marginal (chain_face_last_subset (c.face i) j) (η ((c.face i).face j))) x)) =
      ∑ i : Fin (n + 3), ∑ j : Fin (n + 2), term i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hm :
        marginal (chain_face_last_subset c i)
          (marginal (chain_face_last_subset (c.face i) j) (η ((c.face i).face j))) x =
        marginal (chain_face_face_last_subset c i j) (η ((c.face i).face j)) x :=
      congrFun (marginal_comp (chain_face_last_subset c i)
        (chain_face_last_subset (c.face i) j) (η ((c.face i).face j))) x
    rw [hm]
    dsimp only [term]
    rw [pow_add]
    ring
  rw [hrew, sum_fin_prod_split term]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  obtain ⟨⟨a, b⟩, hab⟩ := p
  dsimp only [term]
  have hm :
      marginal (chain_face_face_last_subset c a (b.pred (Fin.ne_zero_of_lt hab)))
        (η ((c.face a).face (b.pred (Fin.ne_zero_of_lt hab)))) x =
      marginal (chain_face_face_last_subset c b (a.castPred (Fin.ne_last_of_lt hab)))
        (η ((c.face b).face (a.castPred (Fin.ne_last_of_lt hab)))) x :=
    congrFun (marginal_cochain_congr η (c.1 (Fin.last (n + 2))).1 (chain_face_face c hab)
      (chain_face_face_last_subset c a (b.pred (Fin.ne_zero_of_lt hab)))
      (chain_face_face_last_subset c b (a.castPred (Fin.ne_last_of_lt hab)))) x
  rw [hm]
  have hpow : a.1 + (b.pred (Fin.ne_zero_of_lt hab)).1 + 1 =
      b.1 + (a.castPred (Fin.ne_last_of_lt hab)).1 := by
    simp only [Fin.val_pred, Fin.coe_castPred]
    have hlt : a.1 < b.1 := hab
    omega
  rw [← hpow, pow_succ, mul_neg_one]
  ring

/-- Differential $d_0 : A_0^* \to A_1^*$ defined by $d_0(\lambda)_{\alpha\beta} =
\lambda_\beta - \Sigma^{\beta\alpha} \lambda_\alpha$ for $\beta \subset \alpha$. -/
noncomputable def diff0 (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] :
    Potential0 K E →ₗ[ℝ] Cochain1 K E where
  toFun dens p := dens p.1.2 - marginal p.2.subset (dens p.1.1)
  map_add' dens₁ dens₂ := by
    ext p x
    simp only [Pi.add_apply, map_add, Pi.sub_apply]
    ring
  map_smul' c dens := by
    ext p x
    simp only [Pi.smul_apply, map_smul, Pi.sub_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Pointwise evaluation of `diff0`. -/
@[simp, grind =]
lemma diff0_apply (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (dens : Potential0 K E) (p : Chain1 K) :
    diff0 K E dens p = dens p.1.2 - marginal p.2.subset (dens p.1.1) := rfl

/-- Characterization of `diff0 K E dens = 0` ($0$-cocycles $[A_0^*] = \ker d_0$). -/
lemma diff0_eq_zero_iff (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    {dens : Potential0 K E} :
    diff0 K E dens = 0 ↔ ∀ ⦃α β : K⦄ (hβα : β.1 ⊆ α.1), dens β = marginal hβα (dens α) := by
  constructor
  · intro hd α β hβα
    rcases eq_or_lt_of_le hβα with h | h
    · have heq : α = β := Subtype.ext h.symm
      subst heq
      rw [marginal_self]
    · have hp := congrFun hd ⟨(α, β), h⟩
      exact sub_eq_zero.mp hp
  · intro h
    ext p x
    simp only [Pi.zero_apply, diff0_apply, Pi.sub_apply]
    rw [h p.2.subset, sub_self]

/-- Consistent beliefs $\Gamma$ equal $\ker(d_0) \cap \Delta_0$. -/
lemma isConsistentBelief_iff_diff0_eq_zero (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] {q : Potential0 K E} :
    IsConsistentBelief K E q ↔ IsBelief K E q ∧ diff0 K E q = 0 := by
  rw [isConsistentBelief_iff, diff0_eq_zero_iff]

/-- Every global density marginalizes into $\ker(d_0)$: $d_0(\Sigma_\Omega \mu) = 0$. -/
@[simp]
lemma diff0_marginalFamilyGlobal [Finite Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (μ : GlobalObservable E) :
    diff0 K E (marginalFamilyGlobal K E μ) = 0 := by
  rw [diff0_eq_zero_iff]
  intro α β hβα
  exact (marginal_marginalGlobal hβα μ).symm

/-- The product simplex $\Delta_0 = \prod_{\alpha \in K} \Delta_\alpha$ of local beliefs is
convex. -/
theorem convex_isBelief (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] :
    Convex ℝ {q : Potential0 K E | IsBelief K E q} := by
  classical
  let _ : ∀ α : K, Fintype (Microstate E α.1) := fun _ ↦ Pi.instFintype
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isBelief_iff] at hq₁ hq₂ ⊢
  refine fun α ↦ ⟨fun x ↦ add_nonneg (mul_nonneg ha ((hq₁ α).nonneg x))
    (mul_nonneg hb ((hq₂ α).nonneg x)), ?_⟩
  change ∑ x : Microstate E α.1, (a * q₁ α x + b * q₂ α x) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hq₁ α).sum_eq_one,
    (hq₂ α).sum_eq_one, mul_one, mul_one, hab]

/-- The subspace $\Gamma \subseteq \Delta_0$ of consistent beliefs is convex. -/
theorem convex_isConsistentBelief (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] :
    Convex ℝ {q : Potential0 K E | IsConsistentBelief K E q} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isConsistentBelief_iff_diff0_eq_zero] at hq₁ hq₂ ⊢
  refine ⟨convex_isBelief K E hq₁.1 hq₂.1 ha hb hab, ?_⟩
  rw [map_add, map_smul, map_smul, hq₁.2, hq₂.2, smul_zero, smul_zero, add_zero]

/-- Canonical equivalence between hypergraph faces `K` and degree-`0` chains `Chain K 0`. -/
def chain0Equiv (K : Finset (Finset Ω)) : K ≃ Chain K 0 where
  toFun α := ⟨fun _ ↦ α, Fin.elim0⟩
  invFun c := c.1 0
  left_inv _ := rfl
  right_inv c := Chain.ext fun i ↦ by fin_cases i; rfl

/-- Evaluation of `chain0Equiv` at index `0 = Fin.last 0`. -/
@[simp]
lemma chain0Equiv_last (K : Finset (Finset Ω)) (α : K) :
    ((chain0Equiv K α).1 (Fin.last 0)).1 = α.1 := rfl

private lemma cochain0_apply_congr {K : Finset (Finset Ω)} {E : Ω → Type*} (η : Cochain K E 0)
    {c₁ c₂ : Chain K 0} (hc : c₁ = c₂) {x₁ : Microstate E (c₁.1 (Fin.last 0)).1}
    {x₂ : Microstate E (c₂.1 (Fin.last 0)).1} (hx : HEq x₁ x₂) :
    η c₁ x₁ = η c₂ x₂ := by subst hc; cases hx; rfl

/-- Linear equivalence identifying degree-`0` cochains `Cochain K E 0` with `Potential0 K E`. -/
def cochain0EquivPotential0 (K : Finset (Finset Ω)) (E : Ω → Type*) :
    Cochain K E 0 ≃ₗ[ℝ] Potential0 K E where
  toFun η α := η (chain0Equiv K α)
  invFun u c := u (c.1 0)
  left_inv η := by
    ext c x
    exact cochain0_apply_congr η ((chain0Equiv K).apply_symm_apply c) HEq.rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward application of `cochain0EquivPotential0`. -/
@[simp, grind =]
lemma cochain0EquivPotential0_apply (K : Finset (Finset Ω)) (E : Ω → Type*)
    (η : Cochain K E 0) (α : K) :
    cochain0EquivPotential0 K E η α = η (chain0Equiv K α) := rfl

/-- Inverse application of `cochain0EquivPotential0`. -/
@[simp, grind =]
lemma cochain0EquivPotential0_symm_apply (K : Finset (Finset Ω)) (E : Ω → Type*)
    (u : Potential0 K E) (c : Chain K 0) :
    (cochain0EquivPotential0 K E).symm u c = u (c.1 0) := rfl

/-- The general degree-`0` simplicial differential `diff K E 0` specializes under
`cochain0EquivPotential0` and `cochain1EquivCochain` to `diff0 K E`. -/
theorem diff_zero_eq_diff0 (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (dens : Potential0 K E) :
    (cochain1EquivCochain K E).symm (diff K E 0 ((cochain0EquivPotential0 K E).symm dens)) =
      diff0 K E dens := by
  ext p : 1
  change diff K E 0 ((cochain0EquivPotential0 K E).symm dens) (chain1EquivChain K p) =
    diff0 K E dens p
  rw [diff_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    cochain0EquivPotential0_symm_apply, diff0_apply, sub_eq_add_neg]
  congr 1
  exact marginal_self (dens p.1.2)

end ChainsAndDifferential

/-! ### 3. General Divergence ($\delta = d^*$) and Adjoint Uniqueness -/

section DivergenceAndTotalEnergy

variable {Ω : Type*}

/-- Duality pairing on $A_n^* \times A_n$: $\langle \eta, \varphi \rangle = \sum_c
\langle \eta_c, \varphi_c \rangle$. -/
noncomputable def bracket [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (n : ℕ) (η φ : Cochain K E n) : ℝ :=
  ∑ c : Chain K n, localBracket (c.1 (Fin.last n)).1 (η c) (φ c)

/-- Definitional unfolding of `bracket`. -/
lemma bracket_def [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (n : ℕ) (η φ : Cochain K E n) :
    bracket K E n η φ = ∑ c : Chain K n, localBracket (c.1 (Fin.last n)).1 (η c) (φ c) := rfl

/-- Degree-$n$ divergence / codifferential $\delta : A_{n+1} \to A_n$, adjoint to `diff`. -/
noncomputable def div [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) (n : ℕ) :
    Cochain K E (n + 1) →ₗ[ℝ] Cochain K E n where
  toFun φ d := by
    classical
    exact ∑ c : Chain K (n + 1), ∑ i : Fin (n + 2),
      if h : c.face i = d then
        (-1 : ℝ) ^ i.1 • extend (h ▸ chain_face_last_subset c i) (φ c)
      else 0
  map_add' φ₁ φ₂ := by
    classical
    ext d x
    simp only [Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : c.face i = d
    · simp only [dite_eq_left h, Pi.smul_apply, smul_eq_mul, map_add, Pi.add_apply]
      ring
    · simp only [dite_eq_right h, Pi.zero_apply, add_zero]
  map_smul' r φ := by
    classical
    ext d x
    simp only [Pi.smul_apply, Finset.sum_apply, RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : c.face i = d
    · simp only [dite_eq_left h, Pi.smul_apply, smul_eq_mul, map_smul]
      ring
    · simp only [dite_eq_right h, Pi.zero_apply, mul_zero]

/-- Pointwise evaluation of `div`. -/
lemma div_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) (n : ℕ)
    (φ : Cochain K E (n + 1)) (d : Chain K n) :
    div K E n φ d =
      let _ : DecidableEq (Chain K n) := Classical.decEq _
      ∑ c : Chain K (n + 1), ∑ i : Fin (n + 2),
        if h : c.face i = d then
          (-1 : ℝ) ^ i.1 • extend (h ▸ chain_face_last_subset c i) (φ c)
        else 0 := by
  classical
  dsimp [div]

/-- General duality identity $\langle \eta, \delta \varphi \rangle = \langle d \eta,
\varphi \rangle$. -/
lemma bracket_div_eq_bracket_diff [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (n : ℕ) (η : Cochain K E n) (φ : Cochain K E (n + 1)) :
    bracket K E n η (div K E n φ) = bracket K E (n + 1) (diff K E n η) φ := by
  classical
  simp only [bracket_def, div_apply, diff_apply]
  have hL :
      (∑ d : Chain K n, localBracket (d.1 (Fin.last n)).1 (η d)
        (∑ c : Chain K (n + 1), ∑ i : Fin (n + 2),
          if h : c.face i = d then
            (-1 : ℝ) ^ i.1 • extend (h ▸ chain_face_last_subset c i) (φ c)
          else 0)) =
      ∑ c : Chain K (n + 1), ∑ i : Fin (n + 2),
        (-1 : ℝ) ^ i.1 *
          localBracket (c.1 (Fin.last (n + 1))).1
            (marginal (chain_face_last_subset c i) (η (c.face i))) (φ c) := by
    have hpull : ∀ d : Chain K n,
        localBracket (d.1 (Fin.last n)).1 (η d)
          (∑ c : Chain K (n + 1), ∑ i : Fin (n + 2),
            if h : c.face i = d then
              (-1 : ℝ) ^ i.1 • extend (h ▸ chain_face_last_subset c i) (φ c)
            else 0) =
        ∑ c : Chain K (n + 1), ∑ i : Fin (n + 2),
          if h : c.face i = d then
            (-1 : ℝ) ^ i.1 *
              localBracket (d.1 (Fin.last n)).1 (η d)
                (extend (h ▸ chain_face_last_subset c i) (φ c))
          else 0 := by
      intro d
      let _ : Fintype (Microstate E (d.1 (Fin.last n)).1) := Pi.instFintype
      simp only [localBracket_def, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : c.face i = d
      · simp only [dite_eq_left h, Pi.smul_apply, smul_eq_mul]
        have hmul :
            (∑ x : Microstate E (d.1 (Fin.last n)).1,
              η d x * ((-1 : ℝ) ^ i.1 * extend (h ▸ chain_face_last_subset c i) (φ c) x)) =
            ∑ x : Microstate E (d.1 (Fin.last n)).1,
              (-1 : ℝ) ^ i.1 * (η d x * extend (h ▸ chain_face_last_subset c i) (φ c) x) :=
          Finset.sum_congr rfl fun y _ ↦ by ring
        rw [hmul, ← Finset.mul_sum]
      · simp only [dite_eq_right h, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    simp_rw [hpull]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (c.face i)]
    · rw [dite_eq_left rfl]
      congr 1
      exact (duality_marginal_extend (chain_face_last_subset c i) (η (c.face i)) (φ c)).symm
    · intro d _ hd; exact dite_eq_right (Ne.symm hd)
    · simp
  have hR :
      (∑ c : Chain K (n + 1),
        localBracket (c.1 (Fin.last (n + 1))).1
          (∑ i : Fin (n + 2),
            (-1 : ℝ) ^ i.1 • marginal (chain_face_last_subset c i) (η (c.face i)))
          (φ c)) =
      ∑ c : Chain K (n + 1), ∑ i : Fin (n + 2),
        (-1 : ℝ) ^ i.1 *
          localBracket (c.1 (Fin.last (n + 1))).1
            (marginal (chain_face_last_subset c i) (η (c.face i))) (φ c) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let _ : Fintype (Microstate E (c.1 (Fin.last (n + 1))).1) := Pi.instFintype
    simp only [localBracket_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hL, hR]

/-- Chain complex boundary identity $\delta^2 = 0$: `div K E n (div K E (n + 1) φ) = 0`. -/
lemma div_div [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (n : ℕ) (φ : Cochain K E (n + 2)) :
    div K E n (div K E (n + 1) φ) = 0 := by
  classical
  ext d x
  let f (c₂ : Chain K (n + 2)) (j : Fin (n + 3)) (i : Fin (n + 2)) : ℝ :=
    (-1 : ℝ) ^ (j.1 + i.1) *
      if h : (c₂.face j).face i = d then
        extend (h ▸ chain_face_face_last_subset c₂ j i) (φ c₂) x
      else 0
  have h1 :
      div K E n (div K E (n + 1) φ) d x =
        ∑ c₂ : Chain K (n + 2), ∑ j : Fin (n + 3), ∑ i : Fin (n + 2), f c₂ j i := by
    simp only [div_apply, Finset.sum_apply]
    calc
      (∑ c₁ : Chain K (n + 1), ∑ i : Fin (n + 2),
        (if h₁ : c₁.face i = d then
          (-1 : ℝ) ^ i.1 • extend (h₁ ▸ chain_face_last_subset c₁ i)
            (∑ c₂ : Chain K (n + 2), ∑ j : Fin (n + 3),
              if h₂ : c₂.face j = c₁ then
                (-1 : ℝ) ^ j.1 • extend (h₂ ▸ chain_face_last_subset c₂ j) (φ c₂)
              else 0)
        else 0) x)
      = ∑ c₁ : Chain K (n + 1), ∑ i : Fin (n + 2), ∑ c₂ : Chain K (n + 2), ∑ j : Fin (n + 3),
          if h₁ : c₁.face i = d then
            if h₂ : c₂.face j = c₁ then f c₂ j i else 0
          else 0 := by
          refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h₁ : c₁.face i = d
          · simp only [dite_eq_left h₁, Pi.smul_apply, smul_eq_mul, map_sum, Finset.sum_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun c₂ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases h₂ : c₂.face j = c₁
            · have hh : (c₂.face j).face i = d := h₂ ▸ h₁
              have hval :
                  extend (h₁ ▸ chain_face_last_subset c₁ i)
                    (extend (h₂ ▸ chain_face_last_subset c₂ j) (φ c₂)) x =
                  extend (hh ▸ chain_face_face_last_subset c₂ j i) (φ c₂) x := by
                subst h₂ h₁; rfl
              simp only [dite_eq_left h₂, map_smul, Pi.smul_apply, smul_eq_mul, hval, f,
                dite_eq_left hh, pow_add]
              ring
            · simp [h₂]
          · simp [h₁]
      _ = ∑ c₂ : Chain K (n + 2), ∑ j : Fin (n + 3), ∑ i : Fin (n + 2), f c₂ j i := by
          let T (c₂ : Chain K (n + 2)) (c₁ : Chain K (n + 1)) (i : Fin (n + 2)) (j : Fin (n + 3)) :=
            if c₁.face i = d then if c₂.face j = c₁ then f c₂ j i else 0 else 0
          have hswap :
              (∑ c₁, ∑ i, ∑ c₂, ∑ j, T c₂ c₁ i j) = ∑ c₂, ∑ j, ∑ i, ∑ c₁, T c₂ c₁ i j :=
            calc
              _ = ∑ c₁, ∑ c₂, ∑ i, ∑ j, T c₂ c₁ i j :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ c₂, ∑ c₁, ∑ i, ∑ j, T c₂ c₁ i j := Finset.sum_comm
              _ = ∑ c₂, ∑ c₁, ∑ j, ∑ i, T c₂ c₁ i j :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ c₂, ∑ j, ∑ c₁, ∑ i, T c₂ c₁ i j :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = _ :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          rw [show (∑ c₁ : Chain K (n + 1), ∑ i : Fin (n + 2), ∑ c₂ : Chain K (n + 2),
              ∑ j : Fin (n + 3), if h₁ : c₁.face i = d then
                if h₂ : c₂.face j = c₁ then f c₂ j i else 0 else 0) =
              ∑ c₁, ∑ i, ∑ c₂, ∑ j, T c₂ c₁ i j from rfl, hswap]
          refine Finset.sum_congr rfl fun c₂ _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single (c₂.face j)]
          · by_cases h : (c₂.face j).face i = d <;> simp [T, f, h]
          · intro c₁ _ hc₁; dsimp only [T]
            split_ifs with h₁ h₂
            · exact absurd h₂ (Ne.symm hc₁)
            · rfl
            · rfl
          · simp
  rw [h1]
  refine Finset.sum_eq_zero fun c₂ _ ↦ ?_
  rw [sum_fin_prod_split (f c₂)]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  obtain ⟨⟨a, b⟩, hab⟩ := p
  dsimp only [f]
  have hface := chain_face_face c₂ hab
  have hpow : a.1 + (b.pred (Fin.ne_zero_of_lt hab)).1 + 1 =
      b.1 + (a.castPred (Fin.ne_last_of_lt hab)).1 := by
    simp only [Fin.val_pred, Fin.coe_castPred]
    have hlt : a.1 < b.1 := hab
    omega
  by_cases h : (c₂.face a).face (b.pred (Fin.ne_zero_of_lt hab)) = d
  · have h' : (c₂.face b).face (a.castPred (Fin.ne_last_of_lt hab)) = d := hface ▸ h
    have hex :
        extend (h ▸ chain_face_face_last_subset c₂ a
          (b.pred (Fin.ne_zero_of_lt hab))) (φ c₂) x =
        extend (h' ▸ chain_face_face_last_subset c₂ b
          (a.castPred (Fin.ne_last_of_lt hab))) (φ c₂) x := by
      have hx : ∀ d₁ d₂ (hd : d₁ = d₂) (h1 : d₁ = d) (h2 : d₂ = d)
          (s1 : (c₂.1 (Fin.last (n + 2))).1 ⊆ (d₁.1 (Fin.last n)).1)
          (s2 : (c₂.1 (Fin.last (n + 2))).1 ⊆ (d₂.1 (Fin.last n)).1),
          extend (h1 ▸ s1) (φ c₂) x = extend (h2 ▸ s2) (φ c₂) x := by
        intro d₁ d₂ hd h1 h2 _ _; subst hd; subst h1; rfl
      exact hx _ _ hface h h'
        (chain_face_face_last_subset c₂ a (b.pred (Fin.ne_zero_of_lt hab)))
        (chain_face_face_last_subset c₂ b (a.castPred (Fin.ne_last_of_lt hab)))
    rw [dite_eq_left h, dite_eq_left h', hex, ← hpow, pow_succ]
    ring
  · have h' : (c₂.face b).face (a.castPred (Fin.ne_last_of_lt hab)) ≠ d :=
      fun hh ↦ h (hface.trans hh)
    rw [dite_eq_right h, dite_eq_right h']
    ring


/-- The codifferential `div K E n` is uniquely characterized as the dual adjoint of `diff K E n`
with respect to `bracket`. -/
theorem div_unique_of_bracket [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (n : ℕ) (T : Cochain K E (n + 1) →ₗ[ℝ] Cochain K E n) :
    (∀ η φ, bracket K E n η (T φ) = bracket K E (n + 1) (diff K E n η) φ) ↔
      T = div K E n := by
  classical
  constructor
  · intro h
    refine LinearMap.ext fun φ ↦ ?_
    ext c x
    let η₀ : Cochain K E n := fun d y ↦ if hd : d = c then if y = hd ▸ x then 1 else 0 else 0
    have hval : ∀ ψ : Cochain K E n, bracket K E n η₀ ψ = ψ c x := fun ψ ↦ by
      rw [bracket_def, Finset.sum_eq_single c]
      · let _ : Fintype (Microstate E (c.1 (Fin.last n)).1) := Pi.instFintype
        rw [localBracket_def]
        simp [η₀]
      · intro d _ hdc
        let _ : Fintype (Microstate E (d.1 (Fin.last n)).1) := Pi.instFintype
        simp [localBracket_def, η₀, hdc]
      · simp
    have hEq : bracket K E n η₀ (T φ) = bracket K E n η₀ (div K E n φ) :=
      (h η₀ φ).trans (bracket_div_eq_bracket_diff K E n η₀ φ).symm
    rwa [hval, hval] at hEq
  · rintro rfl η φ
    exact bracket_div_eq_bracket_diff K E n η φ

end DivergenceAndTotalEnergy

end Papers.arxiv_2107_12230
