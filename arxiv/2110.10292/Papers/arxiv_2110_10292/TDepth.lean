module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad Gheorghiu, Michele Mosca, Priyanka
   Mukhopadhyay, "T-count and T-depth of any multi-qubit unitary", arXiv:2110.10292,
   https://arxiv.org/abs/2110.10292, DOI: https://doi.org/10.1038/s41534-022-00651-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2110_10292.Algorithm
public import Papers.arxiv_2110_10292.Clifford
public import Papers.arxiv_2110_10292.CliffordStructure
public import Papers.arxiv_2110_10292.Distance
public import Papers.arxiv_2110_10292.Pauli
public import Papers.arxiv_2110_10292.TCount

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# T-Depth Synthesis, Full Generating Set $\mathbb{V}_n$, and Definition A.1

This module formalizes Section 5 (`main.tex` L761–788) and Appendix A.4 (`main.tex` L938–975) of
Gheorghiu, Mosca, and Mukhopadhyay, *"T-count and T-depth of any multi-qubit unitary"*
(`arXiv:2110.10292`):

* Parallel $T/T^\dagger/\mathbb{I}$ layers, circuit T-depth, exact T-depth $\mathcal{T}_d(U)$, and
  $\epsilon$-T-depth $\mathcal{T}_d^\epsilon(W)$.
* The full T-depth-1 generating set
  $\mathbb{V}_n^{\mathrm{full}} = \{ C (\prod_{q} \widetilde{T}_{(q)}) C^\dagger :
  C \in \mathcal{C}_n, \widetilde{T}_q \in \{\mathbb{I}, T, T^\dagger\}, \exists q,
  \widetilde{T}_q \neq \mathbb{I} \}$ (`main.tex` L775), its finiteness, **Theorem A.1**
  (`\label{claim:dense}`, `main.tex` L965–968) on $\mathbb{V}_n^{\mathrm{full}}$, and the
  modified Section 5 decision algorithm (`main.tex` L787).
* **Definition A.1** (`\label{defn:Vn}`, `main.tex` L943–962): the constructive set
  $\mathbb{V}_n^{\mathrm{constr}}$ fixing one Clifford $C(b, P, q)$ per $(b, P, q)$, together with
  unconditional existence of a valid Clifford table (`exists_validCliffordChoice`) and **Fact A.3**
  (`\label{fact:Vn}`, `main.tex` L970–975) $|\mathbb{V}_n^{\mathrm{constr}}| \le 2n \cdot 12^n$.

See `Papers.arxiv_2110_10292.TDepthRefutation` for the symbolic pigeonhole disproof at $n = 7$
showing that Theorem A.1 and Fact A.3 cannot hold simultaneously.

## Main definitions

* `Papers.arxiv_2110_10292.TGateChoice`, `Papers.arxiv_2110_10292.parallelTLayer`:
  parallel layer of $\mathbb{I}/T/T^\dagger$ gates.
* `Papers.arxiv_2110_10292.HasTDepthLe`, `Papers.arxiv_2110_10292.tDepth`,
  `Papers.arxiv_2110_10292.epsTDepth`: T-depth and $\epsilon$-T-depth.
* `Papers.arxiv_2110_10292.fullTDepthOneSet`, `Papers.arxiv_2110_10292.IsValidCliffordChoice`,
  `Papers.arxiv_2110_10292.constructiveVn`: the full and Definition A.1 sets $\mathbb{V}_n$.

## Main results

* `Papers.arxiv_2110_10292.thm_claim_dense_fullTDepthOneSet`: Theorem A.1 (`claim:dense`) on
  $\mathbb{V}_n^{\mathrm{full}}$.
* `Papers.arxiv_2110_10292.fact_Vn_constructiveVn`: Fact A.3 (`fact:Vn`) on
  $\mathbb{V}_n^{\mathrm{constr}}$.
-/

public section

namespace Papers.arxiv_2110_10292

open Matrix Finset Cslib.Quantum

/-! ### Parallel $T/T^\dagger/\mathbb{I}$ layers and T-depth -/

/-- Choice of gate from $\{\mathbb{I}, T, T^\dagger\}$ on a single wire in a parallel T-layer. -/
inductive TGateChoice : Type
  | id
  | t
  | tDag
  deriving DecidableEq, Repr

/-- Explicit equivalence `TGateChoice ≃ Fin 3`. -/
def tGateChoiceEquivFin3 : TGateChoice ≃ Fin 3 where
  toFun
    | .id => 0
    | .t => 1
    | .tDag => 2
  invFun
    | ⟨0, _⟩ => .id
    | ⟨1, _⟩ => .t
    | ⟨2, _⟩ => .tDag
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeTGateChoice : Fintype TGateChoice :=
  Fintype.ofEquiv (Fin 3) tGateChoiceEquivFin3.symm

theorem card_tGateChoice : Fintype.card TGateChoice = 3 := by
  rw [Fintype.card_congr tGateChoiceEquivFin3, Fintype.card_fin]

/-- Eigenphase on $|1\rangle$ corresponding to `TGateChoice`. -/
noncomputable def tChoicePhase : TGateChoice → ℂ
  | .id => 1
  | .t => tPhase
  | .tDag => star tPhase

@[simp] theorem tChoicePhase_id : tChoicePhase .id = 1 := by rfl
@[simp] theorem tChoicePhase_t : tChoicePhase .t = tPhase := by rfl
@[simp] theorem tChoicePhase_tDag : tChoicePhase .tDag = star tPhase := by rfl

/-- Single-qubit gate on wire `q` corresponding to `TGateChoice`. -/
noncomputable def tChoiceGate {n : ℕ} (q : Fin n) : TGateChoice → Gate n
  | .id => 1
  | .t => placedT q
  | .tDag => (placedT q)⁻¹

@[simp] theorem tChoiceGate_id {n : ℕ} (q : Fin n) : tChoiceGate q .id = 1 := by rfl
@[simp] theorem tChoiceGate_t {n : ℕ} (q : Fin n) : tChoiceGate q .t = placedT q := by rfl
@[simp] theorem tChoiceGate_tDag {n : ℕ} (q : Fin n) : tChoiceGate q .tDag = (placedT q)⁻¹ := by rfl

theorem placedT_apply {n : ℕ} (q : Fin n) (y x : Fin n → Bool) :
    (placedT q).val y x = if y = x then (if x q then tPhase else 1) else 0 := by
  rw [placedT_eq_place, place_apply, Gate.phaseT_apply]
  have hiff : ((∀ j : Fin n, (¬∃ i : Fin 1, wire1 q i = j) → y j = x j) ∧
      (y ∘ wire1 q) 0 = (x ∘ wire1 q) 0) ↔ y = x := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hj : j = q
      · subst hj; simpa [wire1_apply] using hon
      · exact hoff j (fun ⟨i, hi⟩ ↦ hj (by simpa [wire1_apply] using hi.symm))
    · intro h; subst h; exact ⟨fun _ _ ↦ rfl, rfl⟩
  by_cases h : y = x
  · subst h
    simp only [↓reduceIte, Function.comp_apply, wire1_apply, tPhase_eq]
    simp
  · simp only [h, ↓reduceIte]
    by_cases h1 : ∀ j : Fin n, (¬∃ i : Fin 1, wire1 q i = j) → y j = x j
    · by_cases h2 : (y ∘ wire1 q) 0 = (x ∘ wire1 q) 0
      · exact (h (hiff.mp ⟨h1, h2⟩)).elim
      · simp only [eq_true h1, h2, ↓reduceIte]
    · simp only [h1, ↓reduceIte]

theorem tChoiceGate_apply {n : ℕ} (q : Fin n) (c : TGateChoice) (y x : Fin n → Bool) :
    (tChoiceGate q c).val y x = if y = x then (if x q then tChoicePhase c else 1) else 0 := by
  cases c with
  | id =>
    simp only [tChoiceGate, Submonoid.coe_one, Matrix.one_apply, tChoicePhase, ite_self]
  | t =>
    simpa [tChoiceGate, tChoicePhase] using placedT_apply q y x
  | tDag =>
    have hinv : ((placedT q)⁻¹).val = (placedT q).valᴴ := by simp [star_eq_conjTranspose]
    rw [tChoiceGate, hinv, conjTranspose_apply, placedT_apply q x y]
    by_cases h : y = x
    · subst h
      simp only [↓reduceIte, tChoicePhase]
      cases y q <;> simp
    · have h' : x ≠ y := Ne.symm h
      simp [h, h']

theorem tChoiceGate_comm {n : ℕ} (q₁ q₂ : Fin n) (c₁ c₂ : TGateChoice) :
    tChoiceGate q₁ c₁ * tChoiceGate q₂ c₂ = tChoiceGate q₂ c₂ * tChoiceGate q₁ c₁ := by
  apply Subtype.ext; ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, tChoiceGate_apply]
  rw [Finset.sum_eq_single y (fun u _ huy ↦ by simp [huy.symm]) (by simp),
    Finset.sum_eq_single y (fun u _ huy ↦ by simp [huy.symm]) (by simp)]
  by_cases h : y = x
  · subst h; simp only [↓reduceIte]; ring
  · simp [h]

/-- Parallel $T/T^\dagger/\mathbb{I}$ layer `∏ q, tChoiceGate q (cfg q)` acting on all $n$
qubits simultaneously. -/
noncomputable def parallelTLayer {n : ℕ} (cfg : Fin n → TGateChoice) : Gate n :=
  ((List.finRange n).map fun q ↦ tChoiceGate q (cfg q)).prod

private lemma list_prod_tChoiceGate_apply {n : ℕ} (cfg : Fin n → TGateChoice) (L : List (Fin n))
    (y x : Fin n → Bool) :
    ((L.map fun q ↦ tChoiceGate q (cfg q)).prod).val y x =
      if y = x then (L.map fun q ↦ if x q then tChoicePhase (cfg q) else 1).prod else 0 := by
  induction L generalizing y with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Submonoid.coe_one, Matrix.one_apply]
  | cons q rest ih =>
    simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, Matrix.mul_apply,
      tChoiceGate_apply, ih]
    rw [Finset.sum_eq_single y (fun u _ huy ↦ by simp [huy.symm]) (by simp)]
    by_cases h : y = x
    · subst h; simp only [↓reduceIte]
    · simp [h]

theorem parallelTLayer_apply {n : ℕ} (cfg : Fin n → TGateChoice) (y x : Fin n → Bool) :
    (parallelTLayer cfg).val y x =
      if y = x then ∏ q : Fin n, (if x q then tChoicePhase (cfg q) else 1) else 0 := by
  rw [parallelTLayer, list_prod_tChoiceGate_apply]
  by_cases h : y = x
  · subst h
    simp only [↓reduceIte]
    have hfin : (List.finRange n).toFinset = (univ : Finset (Fin n)) := by ext q; simp
    rw [← hfin, List.prod_toFinset _ (List.nodup_finRange n)]
  · simp [h]

theorem parallelTLayer_id (n : ℕ) : parallelTLayer (fun _ : Fin n ↦ TGateChoice.id) = 1 := by
  apply Subtype.ext; ext y x
  rw [parallelTLayer_apply, Submonoid.coe_one, Matrix.one_apply]
  simp [tChoicePhase]

theorem parallelTLayer_single {n : ℕ} (q : Fin n) (c : TGateChoice) :
    parallelTLayer (Function.update (fun _ : Fin n ↦ TGateChoice.id) q c) = tChoiceGate q c := by
  apply Subtype.ext; ext y x
  rw [parallelTLayer_apply, tChoiceGate_apply]
  by_cases h : y = x
  · subst h; simp only [↓reduceIte]
    rw [Finset.prod_eq_single q]
    · simp
    · intro j _ hj; simp [Function.update_of_ne hj]
    · intro hmem; exact (hmem (mem_univ _)).elim
  · simp [h]

private lemma placedT_inv_eq_S3_mul_T {n : ℕ} (q : Fin n) :
    (placedT q)⁻¹ = (placedS q * placedS q * placedS q) * placedT q := by
  have hS4 : placedS q * placedS q * placedS q * placedS q = 1 := by
    rw [placedS_eq_place, ← map_mul, ← map_mul, ← map_mul]
    have h4 : phaseS * phaseS * phaseS * phaseS = 1 := by
      simpa [pow_succ, mul_assoc] using phaseS_pow_four
    rw [h4, map_one]
  apply inv_eq_of_mul_eq_one_left
  calc ((placedS q * placedS q * placedS q) * placedT q) * placedT q
      = (placedS q * placedS q * placedS q) * (placedT q * placedT q) := by simp only [mul_assoc]
    _ = placedS q * placedS q * placedS q * placedS q := by rw [placedT_mul_self]
    _ = 1 := hS4

private lemma tChoiceGate_isExactlyImplementable {n : ℕ} (q : Fin n) (c : TGateChoice) :
    IsExactlyImplementable (tChoiceGate q c) := by
  rw [isExactlyImplementable_iff]
  cases c with
  | id =>
    exact ⟨0, [], (fun _ h ↦ nomatch h), by simp [tChoiceGate, phaseGate_zero]⟩
  | t =>
    let gT : PlacedGate n := ⟨1, Gate.phaseT, wire1 q⟩
    refine ⟨0, [gT], ?_, ?_⟩
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg
      rw [mem_cliffordTCircuitGateSet_iff]; exact Or.inr (Or.inr (Or.inr rfl))
    · simp [tChoiceGate, placedT_eq_place, gT, phaseGate_zero, PlacedGate.matrix]
  | tDag =>
    have hS3 : placedS q * placedS q * placedS q ∈ cliffordGroup n :=
      (cliffordGroup n).mul_mem
        ((cliffordGroup n).mul_mem (placedS_mem_cliffordGroup q) (placedS_mem_cliffordGroup q))
        (placedS_mem_cliffordGroup q)
    obtain ⟨cS, hcSo, hcSm⟩ := exists_circuit_of_mem_cliffordGroup hS3
    let gT : PlacedGate n := ⟨1, Gate.phaseT, wire1 q⟩
    refine ⟨0, gT :: cS, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hrest
      · rw [mem_cliffordTCircuitGateSet_iff]; exact Or.inr (Or.inr (Or.inr rfl))
      · exact cliffordCircuitGateSet_subset_cliffordT (hcSo g hrest)
    · rw [tChoiceGate, placedT_inv_eq_S3_mul_T, phaseGate_zero, one_mul, Circuit.matrix_cons,
        hcSm]
      simp [gT, PlacedGate.matrix, placedT_eq_place]

private lemma isExactlyImplementable_mul {n : ℕ} {U V : Gate n}
    (hU : IsExactlyImplementable U) (hV : IsExactlyImplementable V) :
    IsExactlyImplementable (U * V) := by
  rw [isExactlyImplementable_iff] at hU hV ⊢
  obtain ⟨φ₁, c₁, hc₁o, hc₁m⟩ := hU
  obtain ⟨φ₂, c₂, hc₂o, hc₂m⟩ := hV
  refine ⟨φ₁ + φ₂, c₂ ++ c₁, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact hc₂o g h
    · exact hc₁o g h
  · rw [hc₁m, hc₂m, Circuit.matrix_append, phaseGate_add]
    calc phaseGate φ₁ * Circuit.matrix c₁ * (phaseGate φ₂ * Circuit.matrix c₂)
        = phaseGate φ₁ * (Circuit.matrix c₁ * phaseGate φ₂) * Circuit.matrix c₂ := by
          simp only [mul_assoc]
      _ = phaseGate φ₁ * (phaseGate φ₂ * Circuit.matrix c₁) * Circuit.matrix c₂ := by
          rw [phaseGate_mul_comm φ₂]
      _ = phaseGate φ₁ * phaseGate φ₂ * (Circuit.matrix c₁ * Circuit.matrix c₂) := by
          simp only [mul_assoc]

theorem parallelTLayer_isExactlyImplementable {n : ℕ} (cfg : Fin n → TGateChoice) :
    IsExactlyImplementable (parallelTLayer cfg) := by
  rw [parallelTLayer]
  suffices ∀ L : List (Fin n),
      IsExactlyImplementable ((L.map fun q ↦ tChoiceGate q (cfg q)).prod) from
    this (List.finRange n)
  intro L
  induction L with
  | nil =>
    rw [isExactlyImplementable_iff]
    exact ⟨0, [], (fun _ h ↦ nomatch h), by simp [phaseGate_zero]⟩
  | cons q rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact isExactlyImplementable_mul (tChoiceGate_isExactlyImplementable q (cfg q)) ih

/-- Any non-trivial parallel $T/T^\dagger$ layer (with $\exists q, \mathrm{cfg}\, q \neq
\mathbb{I}$) does not lie in $U(1) \cdot \mathcal{C}_n$. -/
theorem parallelTLayer_not_mem_u1_clifford {n : ℕ} {cfg : Fin n → TGateChoice}
    (hq : ∃ q : Fin n, cfg q ≠ TGateChoice.id) :
    ¬∃ (φ : ℝ) (C : Gate n), C ∈ cliffordGroup n ∧
      (parallelTLayer cfg).val = Complex.exp (Complex.I * φ) • C.val := by
  obtain ⟨q, hqne⟩ := hq
  rw [mem_u1_mul_cliffordGroup_iff_normalizes_pauli]
  intro hnorm
  obtain ⟨b, P', hP'⟩ := hnorm (singleX q)
  let x₀ : Fin n → Bool := fun _ ↦ false
  let y₀ : Fin n → Bool := Function.update x₀ q true
  have hLHS : ((parallelTLayer cfg).val * pauliMat (singleX q) * (parallelTLayer cfg).valᴴ) y₀ x₀ =
      tChoicePhase (cfg q) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, parallelTLayer_apply]
    rw [Finset.sum_eq_single x₀ (fun v _ hvx ↦ by simp [hvx.symm]) (by simp)]
    rw [Finset.sum_eq_single y₀ (fun u _ huy ↦ by simp [huy.symm]) (by simp)]
    simp only [↓reduceIte]
    have hX : pauliMat (singleX q) y₀ x₀ = 1 := by
      rw [pauliMat_apply]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      by_cases hj : j = q
      · subst hj
        simp [y₀, x₀, Cslib.Quantum.pauliX_apply]
      · simp [singleX_ne hj, y₀, x₀, Function.update_of_ne hj]
    have hd_x₀ : ∏ j : Fin n, (if x₀ j then tChoicePhase (cfg j) else 1) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by simp [x₀]
    have hd_y₀ : ∏ j : Fin n, (if y₀ j then tChoicePhase (cfg j) else 1) =
        tChoicePhase (cfg q) := by
      rw [Finset.prod_eq_single q]
      · simp [y₀]
      · intro j _ hj; simp [y₀, x₀, Function.update_of_ne hj]
      · intro hmem; exact (hmem (mem_univ _)).elim
    rw [hX, hd_x₀, hd_y₀, star_one, mul_one, mul_one]
  have hpow4_LHS : (tChoicePhase (cfg q)) ^ 4 = -1 := by
    have ht4 : tPhase ^ 4 = -1 := by
      calc tPhase ^ 4 = (tPhase * tPhase) * (tPhase * tPhase) := by ring
        _ = Complex.I * Complex.I := by rw [tPhase_sq]
        _ = -1 := Complex.I_mul_I
    cases hcfg : cfg q with
    | id => exact (hqne hcfg).elim
    | t => simpa [tChoicePhase] using ht4
    | tDag =>
      calc (star tPhase) ^ 4 = star (tPhase ^ 4) := by rw [star_pow]
        _ = star (-1 : ℂ) := by rw [ht4]
        _ = -1 := by simp
  have hpow4_RHS :
      (((if b then (-1 : ℂ) else 1) • pauliMat P') y₀ x₀) ^ 4 = 0 ∨
      (((if b then (-1 : ℂ) else 1) • pauliMat P') y₀ x₀) ^ 4 = 1 := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, pauliMat_apply]
    have hsign4 : (if b then (-1 : ℂ) else 1) ^ 4 = 1 := by cases b <;> norm_num
    rw [hsign4, one_mul, ← Finset.prod_pow]
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I * Complex.I) * (Complex.I * Complex.I) := by ring
        _ = (-1) * (-1) := by rw [Complex.I_mul_I]
        _ = 1 := by norm_num
    have hmI4 : (-Complex.I) ^ 4 = 1 := by
      calc (-Complex.I) ^ 4 = Complex.I ^ 4 := by ring
        _ = 1 := hI4
    have hm14 : (-1 : ℂ) ^ 4 = 1 := by norm_num
    have hfactor : ∀ j : Fin n,
        ((P' j).toMatrix (y₀ j) (x₀ j)) ^ 4 = 0 ∨ ((P' j).toMatrix (y₀ j) (x₀ j)) ^ 4 = 1 := by
      intro j
      cases P' j <;> cases y₀ j <;> cases x₀ j <;>
        simp [Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply,
          Cslib.Quantum.pauliZ_apply, hI4, hmI4, hm14]
    suffices ∀ S : Finset (Fin n),
        (∏ j ∈ S, ((P' j).toMatrix (y₀ j) (x₀ j)) ^ 4) = 0 ∨
        (∏ j ∈ S, ((P' j).toMatrix (y₀ j) (x₀ j)) ^ 4) = 1 from this univ
    intro S
    induction S using Finset.induction_on with
    | empty => right; simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases hfactor a with h0 | h1 <;> rcases ih with h0' | h1'
      · left; simp [h0]
      · left; simp [h0]
      · left; simp [h0']
      · right; simp [h1, h1']
  have hent := congrFun₂ hP' y₀ x₀
  rw [hLHS] at hent
  have hpow := congrArg (· ^ 4) hent
  rw [hpow4_LHS] at hpow
  rcases hpow4_RHS with h0 | h1
  · rw [h0] at hpow; norm_num at hpow
  · rw [h1] at hpow; norm_num at hpow

/-- A unitary $U \in \mathcal{U}_n$ has **T-depth at most $d$** (`main.tex` L768–773) if it is
implemented up to global phase by $d$ parallel $T/T^\dagger/\mathbb{I}$ layers interleaved with
arbitrary $n$-qubit Clifford unitaries. -/
def HasTDepthLe {n : ℕ} (U : Gate n) (d : ℕ) : Prop :=
  ∃ (φ : ℝ) (C₀ : Gate n) (layers : List ((Fin n → TGateChoice) × Gate n)),
    C₀ ∈ cliffordGroup n ∧
    layers.length = d ∧
    (∀ p ∈ layers, p.2 ∈ cliffordGroup n) ∧
    U = phaseGate φ * C₀ * (layers.map fun p ↦ parallelTLayer p.1 * p.2).prod

theorem hasTDepthLe_iff {n : ℕ} {U : Gate n} {d : ℕ} :
    HasTDepthLe U d ↔
      ∃ (φ : ℝ) (C₀ : Gate n) (layers : List ((Fin n → TGateChoice) × Gate n)),
        C₀ ∈ cliffordGroup n ∧ layers.length = d ∧ (∀ p ∈ layers, p.2 ∈ cliffordGroup n) ∧
        U = phaseGate φ * C₀ * (layers.map fun p ↦ parallelTLayer p.1 * p.2).prod := by
  rfl

/-- The **T-depth** $\mathcal{T}_d(U)$ of an exactly implementable unitary (`main.tex` L772–773).
-/
noncomputable def tDepth {n : ℕ} (U : Gate n) : ℕ :=
  sInf {d : ℕ | HasTDepthLe U d}

/-- The **$\epsilon$-T-depth** $\mathcal{T}_d^\epsilon(W)$ (`main.tex` L784): minimum T-depth
over all $U \in \mathcal{J}_n$ within global-phase-invariant distance $\epsilon$ of $W$. -/
noncomputable def epsTDepth {n : ℕ} (ε : ℝ) (W : Gate n) : ℕ :=
  sInf {d : ℕ | ∃ U : Gate n, IsExactlyImplementable U ∧ globalPhaseDist U W ≤ ε ∧ tDepth U = d}

theorem hasTDepthLe_iff_isExactlyImplementable {n : ℕ} (U : Gate n) :
    (∃ d : ℕ, HasTDepthLe U d) ↔ IsExactlyImplementable U := by
  constructor
  · rintro ⟨d, φ, C₀, layers, hC₀, _, hlayers, hEq⟩
    rw [hEq, mul_assoc]
    have hC₀_impl : IsExactlyImplementable C₀ := isExactlyImplementable_of_mem_cliffordGroup hC₀
    have hprod_impl : ∀ ls : List ((Fin n → TGateChoice) × Gate n),
        (∀ p ∈ ls, p.2 ∈ cliffordGroup n) →
        IsExactlyImplementable ((ls.map fun p ↦ parallelTLayer p.1 * p.2).prod) := by
      intro ls
      induction ls with
      | nil =>
        intro _
        rw [isExactlyImplementable_iff]
        exact ⟨0, [], (fun _ h ↦ nomatch h), by simp [phaseGate_zero]⟩
      | cons p rest ih =>
        intro hls
        simp only [List.map_cons, List.prod_cons]
        have hp2 := isExactlyImplementable_of_mem_cliffordGroup (hls p (List.mem_cons_self ..))
        exact isExactlyImplementable_mul
          (isExactlyImplementable_mul (parallelTLayer_isExactlyImplementable p.1) hp2)
          (ih fun q hq ↦ hls q (List.mem_cons_of_mem p hq))
    exact isExactlyImplementable_phase_mul φ
      (isExactlyImplementable_mul hC₀_impl (hprod_impl layers hlayers))
  · intro hU
    obtain ⟨φ, C₀, Ps, _, hC₀, _, _, _, hPs_conj, hUeq⟩ := thm_decompose hU
    suffices ∀ L : List (PauliLabel n),
        (∀ P ∈ L, ∃ (q : Fin n) (C : Gate n), C ∈ cliffordGroup n ∧
          pauliRot P = C * placedT q * C⁻¹) →
        ∃ (C_l : Gate n) (layers : List ((Fin n → TGateChoice) × Gate n)),
          C_l ∈ cliffordGroup n ∧ (∀ p ∈ layers, p.2 ∈ cliffordGroup n) ∧
          (L.map pauliRot).prod = C_l * (layers.map fun p ↦ parallelTLayer p.1 * p.2).prod by
      obtain ⟨C_l, layers, hCl, hlayers, hL⟩ := this Ps
        (fun P hP ↦ by obtain ⟨q, C, hC, _, hrot⟩ := hPs_conj P hP; exact ⟨q, C, hC, hrot⟩)
      have hright : ∀ (ls : List ((Fin n → TGateChoice) × Gate n)),
          (∀ q ∈ ls, q.2 ∈ cliffordGroup n) →
          ∃ (C_r : Gate n) (ls' : List ((Fin n → TGateChoice) × Gate n)),
            C_r ∈ cliffordGroup n ∧ (∀ q ∈ ls', q.2 ∈ cliffordGroup n) ∧
            (ls.map fun q ↦ parallelTLayer q.1 * q.2).prod * C₀ =
              C_r * (ls'.map fun q ↦ parallelTLayer q.1 * q.2).prod := by
        intro ls hls
        induction ls with
        | nil => exact ⟨C₀, [], hC₀, (fun _ h ↦ nomatch h), by simp⟩
        | cons q qs ihq =>
          obtain ⟨C_r, qs', hCr, hqs', heq⟩ := ihq fun r hr ↦ hls r (List.mem_cons_of_mem q hr)
          refine ⟨1, (q.1, q.2 * C_r) :: qs', (cliffordGroup n).one_mem, ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact (cliffordGroup n).mul_mem (hls q (List.mem_cons_self ..)) hCr
            · exact hqs' r hr'
          · simp only [List.map_cons, List.prod_cons, one_mul, mul_assoc]
            rw [heq]
      obtain ⟨C_r, ls', hCr, hls', hprod⟩ := hright layers hlayers
      refine ⟨ls'.length, φ, C_l * C_r, ls', (cliffordGroup n).mul_mem hCl hCr, rfl, hls', ?_⟩
      rw [hUeq, hL, mul_assoc (phaseGate φ), mul_assoc C_l, hprod]
      simp only [mul_assoc]
    intro L hL
    induction L with
    | nil => exact ⟨1, [], (cliffordGroup n).one_mem, (fun _ h ↦ nomatch h), by simp⟩
    | cons P rest ih =>
      obtain ⟨q, C, hC, hrot⟩ := hL P (List.mem_cons_self ..)
      obtain ⟨C_r, rest_l, hCr, hrest_l, hrest_eq⟩ := ih fun Q hQ ↦ hL Q (List.mem_cons_of_mem P hQ)
      let cfg : Fin n → TGateChoice := Function.update (fun _ ↦ TGateChoice.id) q TGateChoice.t
      have hlayer : parallelTLayer cfg = placedT q := by
        simpa [cfg, tChoiceGate] using parallelTLayer_single q TGateChoice.t
      refine ⟨C, (cfg, C⁻¹ * C_r) :: rest_l, hC, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact (cliffordGroup n).mul_mem ((cliffordGroup n).inv_mem hC) hCr
        · exact hrest_l p hp'
      · simp only [List.map_cons, List.prod_cons, hrot, hrest_eq, hlayer, mul_assoc]

theorem tDepth_le_of_hasTDepthLe {n : ℕ} {U : Gate n} {d : ℕ} (h : HasTDepthLe U d) :
    tDepth U ≤ d :=
  Nat.sInf_le h

theorem hasTDepthLe_tDepth {n : ℕ} {U : Gate n} (hU : IsExactlyImplementable U) :
    HasTDepthLe U (tDepth U) :=
  Nat.sInf_mem (s := {d : ℕ | HasTDepthLe U d}) ((hasTDepthLe_iff_isExactlyImplementable U).mpr hU)

theorem tDepth_eq_zero_iff {n : ℕ} {U : Gate n} (hU : IsExactlyImplementable U) :
    tDepth U = 0 ↔
      ∃ (φ : ℝ) (C : Gate n), C ∈ cliffordGroup n ∧ U = phaseGate φ * C := by
  constructor
  · intro h0
    have hle := hasTDepthLe_tDepth hU
    rw [h0] at hle
    obtain ⟨φ, C₀, layers, hC₀, hlen, _, hEq⟩ := hle
    have hnil : layers = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    exact ⟨φ, C₀, hC₀, by simpa using hEq⟩
  · rintro ⟨φ, C, hC, hEq⟩
    have h0 : HasTDepthLe U 0 := ⟨φ, C, [], hC, rfl, (fun _ h ↦ nomatch h), by simpa using hEq⟩
    exact Nat.eq_zero_of_le_zero (tDepth_le_of_hasTDepthLe h0)

theorem epsTDepth_zero_eq_tDepth {n : ℕ} {W : Gate n} (hW : IsExactlyImplementable W) :
    epsTDepth 0 W = tDepth W := by
  have hmem : tDepth W ∈ {d : ℕ | ∃ U : Gate n, IsExactlyImplementable U ∧
      globalPhaseDist U W ≤ 0 ∧ tDepth U = d} := ⟨W, hW, by simp, rfl⟩
  have hle : epsTDepth 0 W ≤ tDepth W := Nat.sInf_le hmem
  have hmin := Nat.sInf_mem (s := {d : ℕ | ∃ U : Gate n, IsExactlyImplementable U ∧
      globalPhaseDist U W ≤ 0 ∧ tDepth U = d}) ⟨tDepth W, hmem⟩
  obtain ⟨U, _, hd0, htU⟩ := hmin
  change tDepth U = epsTDepth 0 W at htU
  have hd_eq : globalPhaseDist U W = 0 := le_antisymm hd0 (globalPhaseDist_nonneg U W)
  obtain ⟨φ, hEq⟩ := (globalPhaseDist_eq_zero_iff U W).mp hd_eq
  have hU_eq : U = phaseGate φ * W := Subtype.ext (by simp [hEq])
  have ht_eq : tDepth U = tDepth W := by
    have hiff : ∀ d, HasTDepthLe U d ↔ HasTDepthLe W d := fun d ↦ by
      constructor
      · rintro ⟨ψ, C₀, layers, hC₀, hlen, hlayers, hU'⟩
        refine ⟨ψ - φ, C₀, layers, hC₀, hlen, hlayers, ?_⟩
        have hph : phaseGate (n := n) (-φ) * U = W := by
          rw [hU_eq, ← mul_assoc, ← phaseGate_add, neg_add_cancel, phaseGate_zero, one_mul]
        rw [← hph, hU', ← mul_assoc, ← mul_assoc, ← phaseGate_add, sub_eq_add_neg, add_comm]
      · rintro ⟨ψ, C₀, layers, hC₀, hlen, hlayers, hW'⟩
        refine ⟨φ + ψ, C₀, layers, hC₀, hlen, hlayers, ?_⟩
        rw [hU_eq, hW', ← mul_assoc, ← mul_assoc, ← phaseGate_add]
    simp [tDepth, hiff]
  omega

/-! ### Full T-depth-1 set $\mathbb{V}_n^{\mathrm{full}}$, finiteness, and Theorem A.1 -/

/-- The full T-depth-1 generating set (`main.tex` L775):
$\mathbb{V}_n^{\mathrm{full}} = \{ C \bigl(\prod_q \widetilde{T}_{(q)}\bigr) C^\dagger :
C \in \mathcal{C}_n,\; \widetilde{T}_q \in \{\mathbb{I}, T, T^\dagger\},\;
\exists q,\, \widetilde{T}_q \neq \mathbb{I} \}$. -/
def fullTDepthOneSet (n : ℕ) : Set (Gate n) :=
  {V : Gate n | ∃ (C : Gate n) (cfg : Fin n → TGateChoice),
    C ∈ cliffordGroup n ∧ (∃ q : Fin n, cfg q ≠ TGateChoice.id) ∧
    V = C * parallelTLayer cfg * C⁻¹}

theorem mem_fullTDepthOneSet_iff {n : ℕ} {V : Gate n} :
    V ∈ fullTDepthOneSet n ↔
      ∃ (C : Gate n) (cfg : Fin n → TGateChoice),
        C ∈ cliffordGroup n ∧ (∃ q : Fin n, cfg q ≠ TGateChoice.id) ∧
        V = C * parallelTLayer cfg * C⁻¹ := by
  rfl

theorem tDepth_eq_one_of_mem_fullTDepthOneSet {n : ℕ} {V : Gate n}
    (hV : V ∈ fullTDepthOneSet n) : tDepth V = 1 := by
  obtain ⟨C, cfg, hC, hq, rfl⟩ := hV
  have hle : HasTDepthLe (C * parallelTLayer cfg * C⁻¹) 1 :=
    ⟨0, C, [(cfg, C⁻¹)], hC, rfl, fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp; exact (cliffordGroup n).inv_mem hC,
      by simp [phaseGate_zero, mul_assoc]⟩
  have h1 : tDepth (C * parallelTLayer cfg * C⁻¹) ≤ 1 := tDepth_le_of_hasTDepthLe hle
  have hImpl : IsExactlyImplementable (C * parallelTLayer cfg * C⁻¹) :=
    (hasTDepthLe_iff_isExactlyImplementable _).mp ⟨1, hle⟩
  have hne0 : tDepth (C * parallelTLayer cfg * C⁻¹) ≠ 0 := by
    intro h0
    obtain ⟨φ, D, hD, hEq⟩ := (tDepth_eq_zero_iff hImpl).mp h0
    apply parallelTLayer_not_mem_u1_clifford hq
    refine ⟨φ, C⁻¹ * D * C,
      (cliffordGroup n).mul_mem ((cliffordGroup n).mul_mem ((cliffordGroup n).inv_mem hC) hD) hC,
      ?_⟩
    have hL : parallelTLayer cfg = phaseGate φ * (C⁻¹ * D * C) := by
      calc parallelTLayer cfg
          = C⁻¹ * (C * parallelTLayer cfg * C⁻¹) * C := by simp [mul_assoc]
        _ = C⁻¹ * (phaseGate φ * D) * C := by rw [hEq]
        _ = (C⁻¹ * phaseGate φ) * D * C := by simp only [mul_assoc]
        _ = (phaseGate φ * C⁻¹) * D * C := by rw [phaseGate_mul_comm]
        _ = phaseGate φ * (C⁻¹ * D * C) := by simp only [mul_assoc]
    rw [hL]
    simp
  omega

/-- Each conjugated gate $C \widetilde{T}_{(q)} C^\dagger$ depends only on $(b, P, c)$ where
$C Z_{(q)} C^\dagger = (-1)^b P$. -/
private noncomputable def pauliTChoiceMat {n : ℕ} :
    Bool × PauliLabel n × TGateChoice → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | (_, _, .id) => 1
  | (b, P, .t) =>
      ((1 + tPhase) / 2) • (1 : Matrix _ _ ℂ) +
      ((if b then (-1 : ℂ) else 1) * ((1 - tPhase) / 2)) • pauliMat P
  | (b, P, .tDag) =>
      ((1 + star tPhase) / 2) • (1 : Matrix _ _ ℂ) +
      ((if b then (-1 : ℂ) else 1) * ((1 - star tPhase) / 2)) • pauliMat P

private lemma conj_tChoiceGate_eq_pauliTChoiceMat {n : ℕ} {C : Gate n} {q : Fin n}
    {b : Bool} {P : PauliLabel n} (c : TGateChoice)
    (hconj : C.val * pauliMat (singleZ q) * C.valᴴ = (if b then (-1 : ℂ) else 1) • pauliMat P) :
    (C * tChoiceGate q c * C⁻¹).val = pauliTChoiceMat (b, P, c) := by
  have hCC : C.val * C.valᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp C.2
  have hinv : (C⁻¹).val = C.valᴴ := by simp [star_eq_conjTranspose]
  have hT : (C * placedT q * C⁻¹).val = pauliTChoiceMat (b, P, .t) := by
    rw [← pauliRot_singleZ q]
    simp only [Submonoid.coe_mul, hinv, coe_pauliRot, pauliTChoiceMat, tPhase_eq]
    rw [Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hCC, hconj, smul_smul]
    congr 2
    ring
  cases c with
  | id =>
    simp [tChoiceGate, pauliTChoiceMat]
  | t =>
    exact hT
  | tDag =>
    have hdag : (C * (placedT q)⁻¹ * C⁻¹).val = ((C * placedT q * C⁻¹).val)ᴴ := by
      have : C * (placedT q)⁻¹ * C⁻¹ = (C * placedT q * C⁻¹)⁻¹ := by
        simp [mul_assoc]
      rw [this]; simp [star_eq_conjTranspose]
    rw [tChoiceGate, hdag, hT, pauliTChoiceMat, pauliTChoiceMat, conjTranspose_add,
      conjTranspose_smul, conjTranspose_smul, conjTranspose_one, conjTranspose_pauliMat]
    have hs : star (if b then (-1 : ℂ) else 1) = if b then (-1 : ℂ) else 1 := by
      cases b <;> simp
    have h1 : star ((1 + tPhase) / 2) = (1 + star tPhase) / 2 := by simp
    have h2 : star ((1 - tPhase) / 2) = (1 - star tPhase) / 2 := by simp
    rw [h1, star_mul', hs, h2, mul_comm]

/-- Finiteness of $\mathbb{V}_n^{\mathrm{full}}$ (`main.tex` L787). -/
theorem finite_fullTDepthOneSet (n : ℕ) : (fullTDepthOneSet n).Finite := by
  let F : (Fin n → Bool × PauliLabel n × TGateChoice) →
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    fun data ↦ ((List.finRange n).map fun q ↦ pauliTChoiceMat (data q)).prod
  have hsub : Subtype.val '' fullTDepthOneSet n ⊆ Set.range F := by
    rintro M ⟨V, ⟨C, cfg, hC, _, rfl⟩, rfl⟩
    have hconj_all : ∀ q : Fin n, ∃ bp : Bool × PauliLabel n,
        C.val * pauliMat (singleZ q) * C.valᴴ = (if bp.1 then (-1 : ℂ) else 1) • pauliMat bp.2 :=
      fun q ↦ by
        obtain ⟨b, P, hP⟩ := clifford_conj_pauli hC (singleZ q)
        exact ⟨(b, P), hP⟩
    choose bp hbp using hconj_all
    refine ⟨fun q ↦ ((bp q).1, (bp q).2, cfg q), ?_⟩
    dsimp only [F]
    have hlist_conj : ∀ L : List (Fin n),
        (C * (L.map fun q ↦ tChoiceGate q (cfg q)).prod * C⁻¹).val =
          (L.map fun q ↦ pauliTChoiceMat ((bp q).1, (bp q).2, cfg q)).prod := by
      intro L
      induction L with
      | nil => simp
      | cons q rest ih =>
        simp only [List.map_cons, List.prod_cons]
        have hsplit : C * (tChoiceGate q (cfg q) *
            (rest.map fun j ↦ tChoiceGate j (cfg j)).prod) * C⁻¹ =
            (C * tChoiceGate q (cfg q) * C⁻¹) *
            (C * (rest.map fun j ↦ tChoiceGate j (cfg j)).prod * C⁻¹) := by
          simp [mul_assoc]
        rw [hsplit, Submonoid.coe_mul, ih, conj_tChoiceGate_eq_pauliTChoiceMat (cfg q) (hbp q)]
    rw [parallelTLayer, hlist_conj]
  exact Set.Finite.of_finite_image ((Set.finite_range F).subset hsub) Subtype.val_injective.injOn

/-- **Theorem A.1** (`\label{claim:dense}`, `main.tex` L965–968) on $\mathbb{V}_n^{\mathrm{full}}$:
every exactly implementable $U \in \mathcal{J}_n$ admits a T-depth-optimal decomposition
$U = e^{i\phi} \bigl(\prod_{i=1}^{\mathcal{T}_d(U)} V_i\bigr) C_0$ with
$\phi \in [0, 2\pi)$, $V_i \in \mathbb{V}_n^{\mathrm{full}}$, and $C_0 \in \mathcal{C}_n$. -/
theorem thm_claim_dense_fullTDepthOneSet {n : ℕ} {U : Gate n} (hU : IsExactlyImplementable U) :
    ∃ (φ : ℝ) (C₀ : Gate n) (Vs : List (Gate n)),
      φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      C₀ ∈ cliffordGroup n ∧
      Vs.length = tDepth U ∧
      (∀ V ∈ Vs, V ∈ fullTDepthOneSet n) ∧
      U = phaseGate φ * Vs.prod * C₀ := by
  obtain ⟨φ₀, C_init, layers, hC_init, hlen, hlayers, hEq⟩ := hasTDepthLe_tDepth hU
  have hpush : ∀ (ls : List ((Fin n → TGateChoice) × Gate n)) (C : Gate n),
      C ∈ cliffordGroup n → (∀ p ∈ ls, p.2 ∈ cliffordGroup n) →
      ∃ (C_f : Gate n) (Vs : List (Gate n)),
        C_f ∈ cliffordGroup n ∧ Vs.length = ls.length ∧
        (∀ V ∈ Vs, ∃ (K : Gate n) (cfg : Fin n → TGateChoice),
          K ∈ cliffordGroup n ∧ V = K * parallelTLayer cfg * K⁻¹) ∧
        C * (ls.map fun p ↦ parallelTLayer p.1 * p.2).prod = Vs.prod * C_f := by
    intro ls
    induction ls with
    | nil =>
      intro C hC _
      exact ⟨C, [], hC, rfl, (fun _ h ↦ nomatch h), by simp⟩
    | cons p rest ih =>
      intro C hC hls
      have hp2 : p.2 ∈ cliffordGroup n := hls p (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.2 ∈ cliffordGroup n :=
        fun q hq ↦ hls q (List.mem_cons_of_mem p hq)
      obtain ⟨C_f, Vs, hCf, hVlen, hVmem, hrest_eq⟩ :=
        ih (C * p.2) ((cliffordGroup n).mul_mem hC hp2) hrest
      refine ⟨C_f, (C * parallelTLayer p.1 * C⁻¹) :: Vs, hCf, by simp [hVlen], ?_, ?_⟩
      · intro V hV
        rcases List.mem_cons.mp hV with rfl | hV'
        · exact ⟨C, p.1, hC, rfl⟩
        · exact hVmem V hV'
      · simp only [List.map_cons, List.prod_cons]
        calc C * (parallelTLayer p.1 * p.2 * (rest.map fun q ↦ parallelTLayer q.1 * q.2).prod)
            = (C * parallelTLayer p.1 * C⁻¹) *
                ((C * p.2) * (rest.map fun q ↦ parallelTLayer q.1 * q.2).prod) := by
                simp [mul_assoc]
          _ = (C * parallelTLayer p.1 * C⁻¹) * (Vs.prod * C_f) := by rw [hrest_eq]
          _ = ((C * parallelTLayer p.1 * C⁻¹) * Vs.prod) * C_f := by simp only [mul_assoc]
  obtain ⟨C₀, Vs, hC₀, hVlen, hVform, hUprod⟩ := hpush layers C_init hC_init hlayers
  obtain ⟨φ, hφ_Ico, hφ_eq⟩ := exists_phaseGate_Ico n φ₀
  have hU_eq : U = phaseGate φ * Vs.prod * C₀ := by
    rw [hEq, mul_assoc (phaseGate φ₀), hUprod, ← mul_assoc, hφ_eq]
  have hVs_nontriv : ∀ V ∈ Vs, V ∈ fullTDepthOneSet n := by
    intro V hV
    obtain ⟨K, cfg, hK, rfl⟩ := hVform V hV
    refine ⟨K, cfg, hK, ?_, rfl⟩
    by_contra hall
    push Not at hall
    have hcfg_id : cfg = fun _ ↦ TGateChoice.id := funext hall
    have hV1 : K * parallelTLayer cfg * K⁻¹ = 1 := by
      rw [hcfg_id, parallelTLayer_id]; simp
    obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hV
    let Vs' := L₁ ++ L₂
    have hprod_eq : Vs'.prod = Vs.prod := by
      dsimp only [Vs']
      rw [hsplit, List.prod_append, List.prod_append, List.prod_cons, hV1, one_mul]
    have hVs'_form : ∀ W ∈ Vs', ∃ (K' : Gate n) (cfg' : Fin n → TGateChoice),
        K' ∈ cliffordGroup n ∧ W = K' * parallelTLayer cfg' * K'⁻¹ := by
      intro W hW
      apply hVform W
      rw [hsplit]
      rcases List.mem_append.mp hW with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    have hblocks_to_layers : ∀ (Ws : List (Gate n)),
        (∀ W ∈ Ws, ∃ (K' : Gate n) (cfg' : Fin n → TGateChoice),
          K' ∈ cliffordGroup n ∧ W = K' * parallelTLayer cfg' * K'⁻¹) →
        HasTDepthLe (phaseGate φ * Ws.prod * C₀) Ws.length := by
      intro Ws hWs
      have hconv : ∀ (Ls : List (Gate n)) (D : Gate n), D ∈ cliffordGroup n →
          (∀ W ∈ Ls, ∃ (K' : Gate n) (cfg' : Fin n → TGateChoice),
            K' ∈ cliffordGroup n ∧ W = K' * parallelTLayer cfg' * K'⁻¹) →
          ∃ (C_l : Gate n) (ly : List ((Fin n → TGateChoice) × Gate n)),
            C_l ∈ cliffordGroup n ∧ ly.length = Ls.length ∧
            (∀ p ∈ ly, p.2 ∈ cliffordGroup n) ∧
            Ls.prod * D = C_l * (ly.map fun p ↦ parallelTLayer p.1 * p.2).prod := by
        intro Ls
        induction Ls with
        | nil =>
          intro D hD _
          exact ⟨D, [], hD, rfl, (fun _ h ↦ nomatch h), by simp⟩
        | cons W rest ih =>
          intro D hD hLs
          obtain ⟨K', cfg', hK', rfl⟩ := hLs W (List.mem_cons_self ..)
          obtain ⟨C_r, ly, hCr, hly_len, hly_mem, hly_eq⟩ :=
            ih D hD (fun W' hW' ↦ hLs W' (List.mem_cons_of_mem _ hW'))
          refine ⟨K', (cfg', K'⁻¹ * C_r) :: ly, hK', by simp [hly_len], ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact (cliffordGroup n).mul_mem ((cliffordGroup n).inv_mem hK') hCr
            · exact hly_mem p hp'
          · simp only [List.prod_cons, List.map_cons, mul_assoc]
            rw [hly_eq]
      obtain ⟨C_l, ly, hCl, hly_len, hly_mem, hly_eq⟩ := hconv Ws C₀ hC₀ hWs
      refine ⟨φ, C_l, ly, hCl, hly_len, hly_mem, ?_⟩
      rw [mul_assoc (phaseGate φ), hly_eq, ← mul_assoc]
    have hlt : HasTDepthLe U Vs'.length := by
      rw [hU_eq, ← hprod_eq]
      exact hblocks_to_layers Vs' hVs'_form
    have hle_t : tDepth U ≤ Vs'.length := tDepth_le_of_hasTDepthLe hlt
    have hlen' : Vs.length = Vs'.length + 1 := by
      simp [Vs', hsplit]; omega
    omega
  exact ⟨φ, C₀, Vs, hφ_Ico, hC₀, hVlen.trans hlen, hVs_nontriv, hU_eq⟩

/-- Converse of Theorem A.1: any product of $d$ blocks in $\mathbb{V}_n^{\mathrm{full}}$ times a
Clifford $C_0$ is exactly implementable with $\mathcal{T}_d(U) \le d$. -/
theorem isExactlyImplementable_of_fullTDepthOneSet_prod {n : ℕ} (φ : ℝ)
    (Vs : List (Gate n)) (hVs : ∀ V ∈ Vs, V ∈ fullTDepthOneSet n)
    {C₀ : Gate n} (hC₀ : C₀ ∈ cliffordGroup n) :
    IsExactlyImplementable (phaseGate φ * Vs.prod * C₀) ∧
      tDepth (phaseGate φ * Vs.prod * C₀) ≤ Vs.length := by
  have hconv : ∀ (Ls : List (Gate n)) (D : Gate n), D ∈ cliffordGroup n →
      (∀ W ∈ Ls, W ∈ fullTDepthOneSet n) →
      ∃ (C_l : Gate n) (ly : List ((Fin n → TGateChoice) × Gate n)),
        C_l ∈ cliffordGroup n ∧ ly.length = Ls.length ∧
        (∀ p ∈ ly, p.2 ∈ cliffordGroup n) ∧
        Ls.prod * D = C_l * (ly.map fun p ↦ parallelTLayer p.1 * p.2).prod := by
    intro Ls
    induction Ls with
    | nil =>
      intro D hD _
      exact ⟨D, [], hD, rfl, (fun _ h ↦ nomatch h), by simp⟩
    | cons W rest ih =>
      intro D hD hLs
      obtain ⟨K', cfg', hK', _, rfl⟩ := hLs W (List.mem_cons_self ..)
      obtain ⟨C_r, ly, hCr, hly_len, hly_mem, hly_eq⟩ :=
        ih D hD (fun W' hW' ↦ hLs W' (List.mem_cons_of_mem _ hW'))
      refine ⟨K', (cfg', K'⁻¹ * C_r) :: ly, hK', by simp [hly_len], ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact (cliffordGroup n).mul_mem ((cliffordGroup n).inv_mem hK') hCr
        · exact hly_mem p hp'
      · simp only [List.prod_cons, List.map_cons, mul_assoc]
        rw [hly_eq]
  obtain ⟨C_l, ly, hCl, hly_len, hly_mem, hly_eq⟩ := hconv Vs C₀ hC₀ hVs
  have hdep : HasTDepthLe (phaseGate φ * Vs.prod * C₀) Vs.length :=
    ⟨φ, C_l, ly, hCl, hly_len, hly_mem, by rw [mul_assoc (phaseGate φ), hly_eq, ← mul_assoc]⟩
  exact ⟨(hasTDepthLe_iff_isExactlyImplementable _).mp ⟨Vs.length, hdep⟩,
    tDepth_le_of_hasTDepthLe hdep⟩

/-- Modified Algorithm 2 for T-depth synthesis (`main.tex` L787) using the full finite generating
set $\mathbb{V}_n^{\mathrm{full}}$: tests whether there is a length-$d$ list of blocks
$V_1, \dots, V_d \in \mathbb{V}_n^{\mathrm{full}}$ whose residual $W^\dagger \prod V_i$ passes
both the amplitude and conjugation tests. -/
def algoDecideTDepth {n : ℕ} (W : Gate n) (d : ℕ) (ε : ℝ) : Prop :=
  ∃ Vs : List (Gate n),
    Vs.length = d ∧ (∀ V ∈ Vs, V ∈ fullTDepthOneSet n) ∧
    let W' := W⁻¹ * Vs.prod
    passesAmplitudeTest W' ε ∧ passesConjugationTest W' ε

/-- Completeness of Section 5's T-depth decision algorithm on $\mathbb{V}_n^{\mathrm{full}}$
(`main.tex` L787). -/
theorem algoDecideTDepth_complete {n : ℕ} {W U : Gate n} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hU : IsExactlyImplementable U) (hd : globalPhaseDist U W ≤ ε) :
    algoDecideTDepth W (tDepth U) ε := by
  obtain ⟨φ, C₀, Vs, _, hC₀mem, hlen, hVs_mem, hUeq⟩ := thm_claim_dense_fullTDepthOneSet hU
  let E : Gate n := U⁻¹ * W
  have htrE : (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖ := by
    have h1 := norm_trace_ge_of_globalPhaseDist_le hε0 (by rwa [globalPhaseDist_symm])
    have hEcoe : E.val = U.valᴴ * W.val := by simp [E, star_eq_conjTranspose]
    have htr : ‖(W.valᴴ * U.val).trace‖ = ‖E.val.trace‖ := by
      have : (W.valᴴ * U.val).trace = star E.val.trace := by
        rw [hEcoe, ← Matrix.trace_conjTranspose, conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      rw [this, norm_star]
    rwa [← htr]
  have hW'_eq : W⁻¹ * Vs.prod = phaseGate (-φ) * (E⁻¹ * C₀⁻¹) := by
    have hW : W = U * E := by simp [E]
    have hphase_inv : (phaseGate (n := n) φ)⁻¹ = phaseGate (-φ) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← phaseGate_add, add_neg_cancel, phaseGate_zero]
    calc W⁻¹ * Vs.prod
        = E⁻¹ * U⁻¹ * Vs.prod := by rw [hW, _root_.mul_inv_rev]
      _ = E⁻¹ * (C₀⁻¹ * (Vs.prod⁻¹ * (phaseGate φ)⁻¹)) * Vs.prod := by
          simp only [hUeq, _root_.mul_inv_rev]
      _ = phaseGate (-φ) * (E⁻¹ * C₀⁻¹) := by
          rw [hphase_inv]
          calc E⁻¹ * (C₀⁻¹ * (Vs.prod⁻¹ * phaseGate (-φ))) * Vs.prod
              = E⁻¹ * C₀⁻¹ * (Vs.prod⁻¹ * (phaseGate (-φ) * Vs.prod)) := by simp only [mul_assoc]
            _ = E⁻¹ * C₀⁻¹ * (Vs.prod⁻¹ * (Vs.prod * phaseGate (-φ))) := by rw [phaseGate_mul_comm]
            _ = E⁻¹ * C₀⁻¹ * phaseGate (-φ) := by simp [mul_assoc]
            _ = phaseGate (-φ) * (E⁻¹ * C₀⁻¹) := (phaseGate_mul_comm (-φ) _).symm
  refine ⟨Vs, hlen, hVs_mem, ?_, ?_⟩
  · rw [hW'_eq]; exact passesAmplitudeTest_of_near_clifford (-φ) hε0 hε1 htrE hC₀mem
  · rw [hW'_eq]; exact passesConjugationTest_of_near_clifford (-φ) hε0 hε1 htrE hC₀mem

/-- Exact optimality of Section 5's T-depth algorithm at $\epsilon = 0$ on
$\mathbb{V}_n^{\mathrm{full}}$. -/
theorem algoMinTDepth_zero_exact {n : ℕ} {W : Gate n} (hW : IsExactlyImplementable W) :
    sInf {d : ℕ | algoDecideTDepth W d 0} = tDepth W := by
  have hmem : algoDecideTDepth W (tDepth W) 0 :=
    algoDecideTDepth_complete le_rfl (by norm_num) hW (by simp)
  have hle : sInf {d : ℕ | algoDecideTDepth W d 0} ≤ tDepth W := Nat.sInf_le hmem
  have hmin : algoDecideTDepth W (sInf {d : ℕ | algoDecideTDepth W d 0}) 0 :=
    Nat.sInf_mem (s := {d : ℕ | algoDecideTDepth W d 0}) ⟨tDepth W, hmem⟩
  obtain ⟨Vs, hlen, hVs_mem, _, hconj⟩ := hmin
  obtain ⟨φ, C, hCmem, hEq⟩ := (passesConjugationTest_zero_iff _).mp hconj
  have hW' : W⁻¹ * Vs.prod = phaseGate φ * C := Subtype.ext (by simp [hEq])
  have hW_eq : W = phaseGate (-φ) * Vs.prod * C⁻¹ := by
    have h1 : Vs.prod = W * (phaseGate φ * C) := by
      calc Vs.prod = W * (W⁻¹ * Vs.prod) := by simp
        _ = W * (phaseGate φ * C) := by rw [hW']
    calc W = W * ((phaseGate φ * C) * (C⁻¹ * phaseGate (-φ))) := by
            have : (phaseGate φ * C) * (C⁻¹ * phaseGate (-φ)) = 1 := by
              calc (phaseGate φ * C) * (C⁻¹ * phaseGate (-φ))
                  = phaseGate φ * (C * C⁻¹) * phaseGate (-φ) := by simp only [mul_assoc]
                _ = phaseGate φ * phaseGate (-φ) := by simp
                _ = 1 := by rw [← phaseGate_add, add_neg_cancel, phaseGate_zero]
            rw [this, mul_one]
      _ = Vs.prod * (C⁻¹ * phaseGate (-φ)) := by rw [← mul_assoc, ← h1]
      _ = Vs.prod * (phaseGate (-φ) * C⁻¹) := by rw [phaseGate_mul_comm]
      _ = (Vs.prod * phaseGate (-φ)) * C⁻¹ := by rw [mul_assoc]
      _ = phaseGate (-φ) * Vs.prod * C⁻¹ := by rw [← phaseGate_mul_comm]
  have hge : tDepth W ≤ sInf {d : ℕ | algoDecideTDepth W d 0} := by
    rw [← hlen, hW_eq]
    exact (isExactlyImplementable_of_fullTDepthOneSet_prod (-φ) Vs hVs_mem
      ((cliffordGroup n).inv_mem hCmem)).2
  omega

/-! ### Definition A.1 (`defn:Vn`) and Fact A.3 (`fact:Vn`) on $\mathbb{V}_n^{\mathrm{constr}}$ -/

/-- Specification of the Clifford lookup table chosen in Step 1(a) of Definition A.1
(`\label{defn:Vn}`, `main.tex` L948): for each signed non-identity Pauli $(-1)^b P$ and qubit
$q \in \mathrm{Fin}\, n$, `cliffChoice b P q` is a Clifford $C \in \mathcal{C}_n$ satisfying
$C Z_{(q)} C^\dagger = (-1)^b P$. -/
def IsValidCliffordChoice (n : ℕ) (cliffChoice : Bool → PauliLabel n → Fin n → Gate n) : Prop :=
  ∀ (b : Bool) (P : PauliLabel n) (q : Fin n), P ≠ pauliId n →
    cliffChoice b P q ∈ cliffordGroup n ∧
    (cliffChoice b P q).val * pauliMat (singleZ q) * (cliffChoice b P q).valᴴ =
      (if b then (-1 : ℂ) else 1) • pauliMat P

/-- Unconditional non-vacuity of `IsValidCliffordChoice`: a valid Clifford table exists for every
$n \in \mathbb{N}$. -/
theorem exists_validCliffordChoice (n : ℕ) :
    ∃ cliffChoice, IsValidCliffordChoice n cliffChoice := by
  have hex : ∀ (b : Bool) (P : PauliLabel n) (q : Fin n),
      ∃ C : Gate n, P ≠ pauliId n →
        C ∈ cliffordGroup n ∧
        C.val * pauliMat (singleZ q) * C.valᴴ = (if b then (-1 : ℂ) else 1) • pauliMat P := by
    intro b P q
    by_cases hP : P = pauliId n
    · exact ⟨1, fun h ↦ (h hP).elim⟩
    · obtain ⟨C, hCmem, hCconj⟩ := fact_cliffConj (singleZ_ne_pauliId q) hP
      cases b with
      | false =>
        exact ⟨C, fun _ ↦ ⟨hCmem, by simpa using hCconj⟩⟩
      | true =>
        refine ⟨C * pauliGate (singleX q), fun _ ↦
          ⟨(cliffordGroup n).mul_mem hCmem (pauliGate_mem_cliffordGroup (singleX q)), ?_⟩⟩
        have hXZ : pauliMat (singleX q) * pauliMat (singleZ q) * (pauliMat (singleX q))ᴴ =
            (-1 : ℂ) • pauliMat (singleZ q) := by
          rw [conjTranspose_pauliMat, pauliMat_conj_pauliMat]
          have hsymp : pauliSympInner (singleX q) (singleZ q) = 1 := by
            rw [pauliSympInner_eq_sum, Finset.sum_eq_single q]
            · simp
            · intro j _ hj; simp [singleX_ne hj, singleZ_ne hj]
            · intro hmem; exact (hmem (mem_univ _)).elim
          have h1 : (1 : ZMod 2).val = 1 := rfl
          rw [hsymp, h1, pow_one]
        simp only [Submonoid.coe_mul, coe_pauliGate, conjTranspose_mul, ↓reduceIte]
        calc C.val * pauliMat (singleX q) * pauliMat (singleZ q) *
              ((pauliMat (singleX q))ᴴ * C.valᴴ)
            = C.val * (pauliMat (singleX q) * pauliMat (singleZ q) *
                (pauliMat (singleX q))ᴴ) * C.valᴴ := by simp only [Matrix.mul_assoc]
          _ = C.val * ((-1 : ℂ) • pauliMat (singleZ q)) * C.valᴴ := by rw [hXZ]
          _ = (-1 : ℂ) • (C.val * pauliMat (singleZ q) * C.valᴴ) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul]
          _ = (-1 : ℂ) • pauliMat P := by rw [hCconj]
  choose f hf using hex
  exact ⟨f, fun b P q hP ↦ hf b P q hP⟩

/-- **Definition A.1** (`\label{defn:Vn}`, `main.tex` L943–962): the constructive subset
$\mathbb{V}_n^{\mathrm{constr}} \subseteq \mathbb{V}_n^{\mathrm{full}}$ obtained by fixing one
Clifford $C = \mathrm{cliffChoice}(b, P, q)$ per $(b, P, q)$ and conjugating every parallel
$T/T^\dagger/\mathbb{I}$ configuration with a non-identity gate on wire $q$. -/
def constructiveVn (n : ℕ) (cliffChoice : Bool → PauliLabel n → Fin n → Gate n) : Set (Gate n) :=
  {V : Gate n | ∃ (b : Bool) (P : PauliLabel n) (q : Fin n) (cfg : Fin n → TGateChoice),
    P ≠ pauliId n ∧ cfg q ≠ TGateChoice.id ∧
    V = cliffChoice b P q * parallelTLayer cfg * (cliffChoice b P q)⁻¹}

theorem constructiveVn_subset_fullTDepthOneSet {n : ℕ}
    {cliffChoice : Bool → PauliLabel n → Fin n → Gate n}
    (hvalid : IsValidCliffordChoice n cliffChoice) :
    constructiveVn n cliffChoice ⊆ fullTDepthOneSet n := by
  rintro V ⟨b, P, q, cfg, hP, hq, rfl⟩
  exact ⟨cliffChoice b P q, cfg, (hvalid b P q hP).1, ⟨q, hq⟩, rfl⟩

/-- **Fact A.3** (`\label{fact:Vn}`, `main.tex` L970–975) holds for Definition A.1's constructive
set $\mathbb{V}_n^{\mathrm{constr}}$: it is finite with
$|\mathbb{V}_n^{\mathrm{constr}}| \le 2n \cdot 12^n$. -/
theorem fact_Vn_constructiveVn (n : ℕ) (cliffChoice : Bool → PauliLabel n → Fin n → Gate n) :
    (constructiveVn n cliffChoice).Finite ∧
      (constructiveVn n cliffChoice).ncard ≤ 2 * n * 12 ^ n := by
  let Idx := Σ (_b : Bool) (_P : {P : PauliLabel n // P ≠ pauliId n}) (q : Fin n),
    {cfg : Fin n → TGateChoice // cfg q ≠ TGateChoice.id}
  let g : Idx → Gate n := fun ⟨b, P, q, cfg⟩ ↦
    cliffChoice b P.1 q * parallelTLayer cfg.1 * (cliffChoice b P.1 q)⁻¹
  have hEq : constructiveVn n cliffChoice = Set.range g := by
    ext V
    constructor
    · rintro ⟨b, P, q, cfg, hP, hq, rfl⟩
      exact ⟨⟨b, ⟨P, hP⟩, q, ⟨cfg, hq⟩⟩, rfl⟩
    · rintro ⟨⟨b, ⟨P, hP⟩, q, ⟨cfg, hq⟩⟩, rfl⟩
      exact ⟨b, P, q, cfg, hP, hq, rfl⟩
  have hfin : (constructiveVn n cliffChoice).Finite := by
    rw [hEq]; exact Set.finite_range g
  refine ⟨hfin, ?_⟩
  rw [hEq]
  have hcard_le : (Set.range g).ncard ≤ Fintype.card Idx := by
    have h1 := Set.ncard_image_le (s := (Set.univ : Set Idx)) (f := g) Set.finite_univ
    rw [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
    exact h1
  refine hcard_le.trans ?_
  have hcard_cfg : ∀ q : Fin n,
      Fintype.card {cfg : Fin n → TGateChoice // cfg q ≠ TGateChoice.id} = 2 * 3 ^ (n - 1) := by
    intro q
    let eqv : {cfg : Fin n → TGateChoice // cfg q ≠ TGateChoice.id} ≃
        {c : TGateChoice // c ≠ TGateChoice.id} × ({i : Fin n // i ≠ q} → TGateChoice) :=
      { toFun := fun cfg ↦ (⟨cfg.1 q, cfg.2⟩, fun i ↦ cfg.1 i.1)
        invFun := fun ⟨c, rest⟩ ↦
          ⟨fun j ↦ if h : j = q then c.1 else rest ⟨j, h⟩, by simp [c.2]⟩
        left_inv := fun cfg ↦ by
          apply Subtype.ext; funext j
          by_cases h : j = q
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨c, rest⟩ ↦ by
          apply Prod.ext
          · apply Subtype.ext; simp
          · funext ⟨i, hi⟩; simp [hi] }
    rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_fun, card_tGateChoice]
    have h2 : Fintype.card {c : TGateChoice // c ≠ TGateChoice.id} = 2 := by
      rw [Fintype.card_subtype_compl, card_tGateChoice, Fintype.card_unique]
    have hrest : Fintype.card {i : Fin n // i ≠ q} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [h2, hrest]
  have hcard_P : Fintype.card {P : PauliLabel n // P ≠ pauliId n} = 4 ^ n - 1 := by
    rw [Fintype.card_subtype_compl, card_pauliLabel, Fintype.card_unique]
  have hcard_Idx : Fintype.card Idx = 2 * (4 ^ n - 1) * (n * (2 * 3 ^ (n - 1))) := by
    simp only [Idx, Fintype.card_sigma, hcard_cfg, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_bool, hcard_P, smul_eq_mul]
    ring
  rw [hcard_Idx]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h4le : 4 ^ (m + 1) - 1 ≤ 4 ^ (m + 1) := Nat.sub_le _ _
    calc 2 * (4 ^ (m + 1) - 1) * ((m + 1) * (2 * 3 ^ m))
        ≤ 2 * 4 ^ (m + 1) * ((m + 1) * (2 * 3 ^ m)) := by gcongr
      _ = 4 * (m + 1) * 4 ^ (m + 1) * 3 ^ m := by ring
      _ ≤ 6 * (m + 1) * 4 ^ (m + 1) * 3 ^ m := by gcongr; norm_num
      _ = 2 * (m + 1) * (4 * 3) ^ (m + 1) := by rw [mul_pow, pow_succ]; ring
      _ = 2 * (m + 1) * 12 ^ (m + 1) := by norm_num

end Papers.arxiv_2110_10292
