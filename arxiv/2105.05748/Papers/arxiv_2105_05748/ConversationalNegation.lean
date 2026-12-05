module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rodatz, Razin A. Shaikh, Lia Yeh,
   "Conversational Negation using Worldly Context in Compositional Distributional Semantics",
   arXiv:2105.05748 (v1), https://arxiv.org/abs/2105.05748. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05748.LogicalNegation

/-!
# Worldly Context, Conversational Negation in DisCoCirc, and Context Weight Functions

Formalizes Sections 4, 5, and 6 of Benjamin Rodatz, Razin A. Shaikh, and Lia Yeh, *Conversational
Negation using Worldly Context in Compositional Distributional Semantics* (`arXiv:2105.05748v1`),
under standard Lean axioms:

1. **Worldly context determination** (`sections/4-ContextDetermination.tex`):
   - Entailment-hierarchy worldly context (`worldlyContextHierarchy`, `IsDecreasingWeights`,
     `isDecreasingWeights_iff_ge_succ`, `isHermitian_worldlyContextHierarchy`,
     `posSemidef_worldlyContextHierarchy`, Equation `\label{eq:wc_wordnet}`).
   - Graded-entailment worldly context (`worldlyContextEntailment`, `worldlyContextFromHyponymy`,
     `posSemidef_worldlyContextEntailment`, Equation `\label{eq:wc_hyp}`).
2. **Conversational negation in DisCoCirc** (`sections/5-ConversationalNegation.tex`):
   - General conversational negation operator (`conversationalNegation`,
     `posSemidef_conversationalNegation`, Equation `\label{fig:conv_neg_framework}`).
   - Section 5.2 worked 4-state example (`\label{sec:local_context}`): `appleState`,
     `orangeState`, `figState`, `movieState`, `fruitState` (`trace_fruitState`,
     `isNormalizedDensity_fruitState`), `negSub_appleState`, and agreement of
     $\neg_{\mathrm{sub}}(\llbracket \text{apple} \rrbracket)$ composed with
     $\llbracket \text{fruit} \rrbracket$ across `spiderInBasis`, `phaser`, `fuzzSpectral`,
     `fuzz`, and `spider` (`conversationalNegation_apple_fruit`,
     `conversationalNegation_apple_fruit_phaser`,
     `conversationalNegation_apple_fruit_fuzzSpectral`,
     `conversationalNegation_apple_fruit_fuzz`,
     `conversationalNegation_apple_fruit_spider`).
3. **Plausibility measures and hypernym weight functions** (`sections/6-Experiments.tex`):
   - Trace similarity (`traceSimilarity`, `traceSimilarity_comm`, `traceSimilarity_self`,
     `traceSimilarity_nonneg`, `abs_traceSimilarity_le_one`,
     `traceSimilarity_mem_Icc_of_isHermitian`, `traceSimilarity_mem_Icc_of_posSemidef`,
     Section 6.2).
   - Hypernym path weights $\mathtt{poly}_x$, $\mathtt{exp}_x$, $\mathtt{hyp}_x$ (`polyWeight`,
     `expWeight`, `hypWeight`, `polyWeight_nonneg`, `expWeight_pos`, `polyWeight_ge_succ`,
     `expWeight_ge_succ`, `isDecreasingWeights_polyWeight`, `isDecreasingWeights_expWeight`,
     `polyWeight_zero`, `expWeight_zero`, `hypWeight_zero`, Section 6.3.4, Equations (18)–(20)).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2105_05748

/-! ### Section 4: Worldly Context Determination -/

section WorldlyContext

variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- **Worldly context from an entailment hierarchy** (`sections/4-ContextDetermination.tex`,
Section 4.1.1, Equation `\label{eq:wc_wordnet}`): for a word $w$ with hypernyms
$h_1, \dots, h_m$ ordered from closest to furthest and weights $p_1, \dots, p_m \in \mathbb{R}$,
$\llbracket \mathrm{wc}_w \rrbracket := \sum_i p_i \llbracket h_i \rrbracket$. -/
def worldlyContextHierarchy {m : ℕ} (p : Fin m → ℝ) (h : Fin m → Matrix n n 𝕜) :
    Matrix n n 𝕜 :=
  ∑ i : Fin m, p i • h i

/-- Definitional expansion of `worldlyContextHierarchy`. -/
theorem worldlyContextHierarchy_def {m : ℕ} (p : Fin m → ℝ) (h : Fin m → Matrix n n 𝕜) :
    worldlyContextHierarchy p h = ∑ i : Fin m, p i • h i := by rfl

/-- Monotonically decreasing hypernym weights $p_i \ge p_{i+1}$ along the hypernym path from
closest to furthest (Section 4.1.1, line 22). -/
def IsDecreasingWeights {m : ℕ} (p : Fin m → ℝ) : Prop :=
  Antitone p

/-- `IsDecreasingWeights p` is definitionally `Antitone p`. -/
theorem isDecreasingWeights_iff_antitone {m : ℕ} (p : Fin m → ℝ) :
    IsDecreasingWeights p ↔ Antitone p := by rfl

/-- Equivalence between `IsDecreasingWeights p` and the adjacent-step inequality
$p_i \ge p_{i+1}$ for all $i$ with $i + 1 < m$ (Section 4.1.1, line 22). -/
theorem isDecreasingWeights_iff_ge_succ {m : ℕ} (p : Fin m → ℝ) :
    IsDecreasingWeights p ↔
      ∀ (i : ℕ) (hi : i + 1 < m), p ⟨i + 1, hi⟩ ≤ p ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  rw [isDecreasingWeights_iff_antitone]
  refine ⟨fun h i hi ↦ h (Fin.mk_le_mk.mpr (Nat.le_succ i)), fun h a b hab ↦ ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
  have haux : ∀ (d : ℕ) (hd : a.1 + d < m), p ⟨a.1 + d, hd⟩ ≤ p a := by
    intro d
    induction d with
    | zero => intro hd; rfl
    | succ d ih =>
      intro hd
      exact (h (a.1 + d) hd).trans (ih (Nat.lt_of_succ_lt hd))
  have hb : b = ⟨a.1 + k, hk ▸ b.2⟩ := Fin.ext hk
  exact hb ▸ haux k (hk ▸ b.2)

/-- `worldlyContextHierarchy p h` is Hermitian whenever each hypernym density matrix $h_i$ is
Hermitian. -/
theorem isHermitian_worldlyContextHierarchy {m : ℕ} (p : Fin m → ℝ)
    {h : Fin m → Matrix n n 𝕜} (hh : ∀ i, (h i).IsHermitian) :
    (worldlyContextHierarchy p h).IsHermitian := by
  rw [worldlyContextHierarchy_def, IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), conjTranspose_smul, RCLike.star_def,
    RCLike.conj_ofReal, (hh i).eq]

/-- `worldlyContextHierarchy p h` is positive semidefinite whenever all weights $p_i$ are
nonnegative and each hypernym density matrix $h_i$ is positive semidefinite. -/
theorem posSemidef_worldlyContextHierarchy {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) {h : Fin m → Matrix n n 𝕜} (hh : ∀ i, (h i).PosSemidef) :
    (worldlyContextHierarchy p h).PosSemidef := by
  rw [worldlyContextHierarchy_def]
  exact posSemidef_sum _ fun i _ ↦ (hh i).smul (hp i)

/-- **Worldly context using entailment encoded in density matrices**
(`sections/4-ContextDetermination.tex`, Section 4.1.2, Equation `\label{eq:wc_hyp}`):
given bidirectional entailment weights $p_i$ ($w \sqsubseteq_{p_i} h_i$) and $q_i$
($h_i \sqsubseteq_{q_i} w$) and a weighting function $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$,
$\llbracket \mathrm{wc}_w \rrbracket := \sum_i f(p_i, q_i) \llbracket h_i \rrbracket$. -/
def worldlyContextEntailment {ι : Type*} [Fintype ι] (f : ℝ → ℝ → ℝ)
    (p q : ι → ℝ) (h : ι → Matrix n n 𝕜) : Matrix n n 𝕜 :=
  ∑ i : ι, f (p i) (q i) • h i

/-- Definitional expansion of `worldlyContextEntailment`. -/
theorem worldlyContextEntailment_def {ι : Type*} [Fintype ι] (f : ℝ → ℝ → ℝ)
    (p q : ι → ℝ) (h : ι → Matrix n n 𝕜) :
    worldlyContextEntailment f p q h = ∑ i : ι, f (p i) (q i) • h i := by rfl

/-- Worldly context derived directly from a graded hyponymy measure
$\mathrm{ent} : \mathrm{Matrix}\,n\,n\,\mathbb{K} \to \mathrm{Matrix}\,n\,n\,\mathbb{K} \to
\mathbb{R}$ (such as $\khyp$, $\kE$, or $\kBA$), setting $p_i = \mathrm{ent}(w, h_i)$ and
$q_i = \mathrm{ent}(h_i, w)$ (Section 4.1.2, lines 30–36). -/
def worldlyContextFromHyponymy {ι : Type*} [Fintype ι]
    (ent : Matrix n n 𝕜 → Matrix n n 𝕜 → ℝ) (f : ℝ → ℝ → ℝ)
    (w : Matrix n n 𝕜) (h : ι → Matrix n n 𝕜) : Matrix n n 𝕜 :=
  worldlyContextEntailment f (fun i ↦ ent w (h i)) (fun i ↦ ent (h i) w) h

/-- Definitional expansion of `worldlyContextFromHyponymy`. -/
theorem worldlyContextFromHyponymy_def {ι : Type*} [Fintype ι]
    (ent : Matrix n n 𝕜 → Matrix n n 𝕜 → ℝ) (f : ℝ → ℝ → ℝ)
    (w : Matrix n n 𝕜) (h : ι → Matrix n n 𝕜) :
    worldlyContextFromHyponymy ent f w h =
      ∑ i : ι, f (ent w (h i)) (ent (h i) w) • h i := by rfl

/-- `worldlyContextEntailment` preserves positive semidefiniteness whenever $f(p_i, q_i) \ge 0$ and
each $h_i$ is positive semidefinite. -/
theorem posSemidef_worldlyContextEntailment {ι : Type*} [Fintype ι]
    {f : ℝ → ℝ → ℝ} {p q : ι → ℝ} (hf : ∀ i, 0 ≤ f (p i) (q i))
    {h : ι → Matrix n n 𝕜} (hh : ∀ i, (h i).PosSemidef) :
    (worldlyContextEntailment f p q h).PosSemidef := by
  rw [worldlyContextEntailment_def]
  exact posSemidef_sum _ fun i _ ↦ (hh i).smul (hf i)

end WorldlyContext

/-! ### Section 5: Conversational Negation in DisCoCirc and Worked Example -/

section ConversationalNegationFramework

variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- **General conversational negation operator in DisCoCirc**
(`sections/5-ConversationalNegation.tex`, Section 5.1, Equation `\label{fig:conv_neg_framework}`):
given a logical negation `neg`, a composition operation `comp`, a word density matrix `w`, and its
worldly context `wc`, conversational negation updates $\neg(\llbracket w \rrbracket)$ by composing
it with $\llbracket \mathrm{wc}_w \rrbracket$. -/
def conversationalNegation
    (neg : Matrix n n 𝕜 → Matrix n n 𝕜)
    (comp : Matrix n n 𝕜 → Matrix n n 𝕜 → Matrix n n 𝕜)
    (w wc : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  comp (neg w) wc

omit [RCLike 𝕜] in
/-- Definitional expansion of `conversationalNegation`. -/
theorem conversationalNegation_def
    (neg : Matrix n n 𝕜 → Matrix n n 𝕜)
    (comp : Matrix n n 𝕜 → Matrix n n 𝕜 → Matrix n n 𝕜)
    (w wc : Matrix n n 𝕜) :
    conversationalNegation neg comp w wc = comp (neg w) wc := by rfl

/-- `conversationalNegation` preserves positive semidefiniteness whenever `neg` and `comp`
preserve positive semidefiniteness. -/
theorem posSemidef_conversationalNegation
    {neg : Matrix n n 𝕜 → Matrix n n 𝕜}
    {comp : Matrix n n 𝕜 → Matrix n n 𝕜 → Matrix n n 𝕜}
    {w wc : Matrix n n 𝕜}
    (hneg : (neg w).PosSemidef) (hwc : wc.PosSemidef)
    (hcomp : ∀ {A B}, A.PosSemidef → B.PosSemidef → (comp A B).PosSemidef) :
    (conversationalNegation neg comp w wc).PosSemidef :=
  hcomp hneg hwc

end ConversationalNegationFramework

/-! ### Section 5.2: Worked 4-State Example `{"apple", "orange", "fig", "movie"}` -/

section WorkedExample

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The pure state density matrix $\llbracket \text{apple} \rrbracket := P_0$ in a 4-element
orthonormal basis `U` of $\{\text{apple}, \text{orange}, \text{fig}, \text{movie}\}$
(`sections/5-ConversationalNegation.tex`, Section 5.2, line 25). -/
def appleState (U : Matrix.unitaryGroup (Fin 4) 𝕜) : Matrix (Fin 4) (Fin 4) 𝕜 :=
  basisProjector U 0

/-- Definitional expansion of `appleState`. -/
theorem appleState_def (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    appleState U = basisProjector U 0 := by rfl

/-- The pure state density matrix $\llbracket \text{orange} \rrbracket := P_1$ in the 4-element
orthonormal basis `U`. -/
def orangeState (U : Matrix.unitaryGroup (Fin 4) 𝕜) : Matrix (Fin 4) (Fin 4) 𝕜 :=
  basisProjector U 1

/-- Definitional expansion of `orangeState`. -/
theorem orangeState_def (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    orangeState U = basisProjector U 1 := by rfl

/-- The pure state density matrix $\llbracket \text{fig} \rrbracket := P_2$ in the 4-element
orthonormal basis `U`. -/
def figState (U : Matrix.unitaryGroup (Fin 4) 𝕜) : Matrix (Fin 4) (Fin 4) 𝕜 :=
  basisProjector U 2

/-- Definitional expansion of `figState`. -/
theorem figState_def (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    figState U = basisProjector U 2 := by rfl

/-- The pure state density matrix $\llbracket \text{movie} \rrbracket := P_3$ in the 4-element
orthonormal basis `U`. -/
def movieState (U : Matrix.unitaryGroup (Fin 4) 𝕜) : Matrix (Fin 4) (Fin 4) 𝕜 :=
  basisProjector U 3

/-- Definitional expansion of `movieState`. -/
theorem movieState_def (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    movieState U = basisProjector U 3 := by rfl

/-- The worldly context $\llbracket \text{fruit} \rrbracket :=
\frac{1}{2}\llbracket \text{apple} \rrbracket + \frac{1}{3}\llbracket \text{orange} \rrbracket +
\frac{1}{6}\llbracket \text{fig} \rrbracket$ for $\text{apple}$ in Section 5.2 (line 34). -/
def fruitState (U : Matrix.unitaryGroup (Fin 4) 𝕜) : Matrix (Fin 4) (Fin 4) 𝕜 :=
  (1 / 2 : ℝ) • appleState U + (1 / 3 : ℝ) • orangeState U + (1 / 6 : ℝ) • figState U

/-- Definitional expansion of `fruitState`. -/
theorem fruitState_def (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    fruitState U =
      (1 / 2 : ℝ) • appleState U + (1 / 3 : ℝ) • orangeState U +
        (1 / 6 : ℝ) • figState U := by rfl

private def fruitEigenvalues : Fin 4 → ℝ := ![1 / 2, 1 / 3, 1 / 6, 0]

private lemma fruitEigenvalues_injective : Function.Injective fruitEigenvalues := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [fruitEigenvalues] at hij ⊢

/-- Diagonal representation of `fruitState U` as $U \mathrm{diag}(1/2, 1/3, 1/6, 0) U^\dagger$. -/
theorem fruitState_eq_conj_diagonal (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    fruitState U =
      (U : Matrix (Fin 4) (Fin 4) 𝕜) *
        Matrix.diagonal (RCLike.ofReal ∘ ![1 / 2, 1 / 3, 1 / 6, 0]) *
        (U : Matrix (Fin 4) (Fin 4) 𝕜)ᴴ := by
  rw [conj_diagonal_eq_sum_basisProjector, Fin.sum_univ_four]
  simp [fruitState, appleState, orangeState, figState, RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- `fruitState U` has trace $1$ and is a normalized density matrix ($0 \sqsubseteq
\llbracket \text{fruit} \rrbracket \sqsubseteq I$). -/
theorem trace_fruitState (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    (fruitState U).trace = 1 := by
  have hU : (U : Matrix (Fin 4) (Fin 4) 𝕜)ᴴ * (U : Matrix (Fin 4) (Fin 4) 𝕜) = 1 :=
    Unitary.coe_star_mul_self U
  rw [fruitState_eq_conj_diagonal, trace_mul_cycle, hU,
    Matrix.one_mul, trace_diagonal, Fin.sum_univ_four]
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ) + 1 / 3 + 1 / 6 + 0 = 1)

theorem isNormalizedDensity_fruitState (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    IsNormalizedDensity (fruitState U) := by
  refine ⟨?_, ?_⟩
  · rw [fruitState_eq_conj_diagonal]
    refine PosSemidef.mul_mul_conjTranspose_same ?_ (U : Matrix (Fin 4) (Fin 4) 𝕜)
    rw [posSemidef_diagonal_iff]
    intro i; rw [Function.comp_apply, RCLike.ofReal_nonneg]; fin_cases i <;> norm_num
  · have h1 : (1 : Matrix (Fin 4) (Fin 4) 𝕜) =
        (U : Matrix (Fin 4) (Fin 4) 𝕜) *
          Matrix.diagonal ((RCLike.ofReal (K := 𝕜)) ∘ ![1, 1, 1, 1]) *
          (U : Matrix (Fin 4) (Fin 4) 𝕜)ᴴ := by
      rw [conj_diagonal_eq_sum_basisProjector, ← sum_basisProjector U]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      fin_cases i <;> simp
    rw [h1, fruitState_eq_conj_diagonal, ← Matrix.sub_mul, ← Matrix.mul_sub]
    refine PosSemidef.mul_mul_conjTranspose_same ?_ (U : Matrix (Fin 4) (Fin 4) 𝕜)
    have hdiag :
        Matrix.diagonal ((RCLike.ofReal (K := 𝕜)) ∘ ![1, 1, 1, 1]) -
            Matrix.diagonal ((RCLike.ofReal (K := 𝕜)) ∘ ![1 / 2, 1 / 3, 1 / 6, 0]) =
          Matrix.diagonal ((RCLike.ofReal (K := 𝕜)) ∘ ![1 / 2, 2 / 3, 5 / 6, 1]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [map_inv₀, map_div₀, map_ofNat] <;> norm_num
    rw [hdiag, posSemidef_diagonal_iff]
    intro i; rw [Function.comp_apply, RCLike.ofReal_nonneg]; fin_cases i <;> norm_num

/-- **Section 5.2 logical negation equation** (`sections/5-ConversationalNegation.tex`, line 38):
$\neg_{\mathrm{sub}}(\llbracket \text{apple} \rrbracket) =
\llbracket \text{orange} \rrbracket + \llbracket \text{fig} \rrbracket +
\llbracket \text{movie} \rrbracket$. -/
theorem negSub_appleState (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    negSub (appleState U) = orangeState U + figState U + movieState U := by
  have hsum := sum_basisProjector U
  rw [Fin.sum_univ_four] at hsum
  rw [negSub_def, ← hsum, appleState, orangeState, figState, movieState]
  abel

private lemma negSub_appleState_eq_conj_diagonal (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    negSub (appleState U) =
      (U : Matrix (Fin 4) (Fin 4) 𝕜) *
        Matrix.diagonal (RCLike.ofReal ∘ ![0, 1, 1, 1]) *
        (U : Matrix (Fin 4) (Fin 4) 𝕜)ᴴ := by
  rw [conj_diagonal_eq_sum_basisProjector, Fin.sum_univ_four, negSub_appleState]
  simp [orangeState, figState, movieState]

/-- **Section 5.2 conversational negation equation** (`sections/5-ConversationalNegation.tex`,
line 43): composing $\neg_{\mathrm{sub}}(\llbracket \text{apple} \rrbracket)$ with the worldly
context $\llbracket \text{fruit} \rrbracket$ via `spider` in the orthonormal basis `U` yields
$\frac{1}{3}\llbracket \text{orange} \rrbracket + \frac{1}{6}\llbracket \text{fig} \rrbracket$,
eliminating both $\llbracket \text{apple} \rrbracket$ and $\llbracket \text{movie} \rrbracket$
while preserving the exact relative proportions of the non-apple fruits. -/
theorem conversationalNegation_apple_fruit (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    conversationalNegation negSub (spiderInBasis U) (appleState U) (fruitState U) =
      (1 / 3 : ℝ) • orangeState U + (1 / 6 : ℝ) • figState U := by
  have hU : (U : Matrix (Fin 4) (Fin 4) 𝕜)ᴴ * (U : Matrix (Fin 4) (Fin 4) 𝕜) = 1 :=
    Unitary.coe_star_mul_self U
  have hconj (d : Fin 4 → 𝕜) :
      (U : Matrix (Fin 4) (Fin 4) 𝕜)ᴴ *
          ((U : Matrix (Fin 4) (Fin 4) 𝕜) * Matrix.diagonal d *
            (U : Matrix (Fin 4) (Fin 4) 𝕜)ᴴ) *
          (U : Matrix (Fin 4) (Fin 4) 𝕜) = Matrix.diagonal d := by
    simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have target_diag :
      (1 / 3 : ℝ) • orangeState U + (1 / 6 : ℝ) • figState U =
        (U : Matrix (Fin 4) (Fin 4) 𝕜) *
          Matrix.diagonal (RCLike.ofReal ∘ ![0, 1 / 3, 1 / 6, 0]) *
          (U : Matrix (Fin 4) (Fin 4) 𝕜)ᴴ := by
    rw [conj_diagonal_eq_sum_basisProjector, Fin.sum_univ_four]
    simp [orangeState, figState, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rw [conversationalNegation_def, spiderInBasis_eq_conj_hadamard,
    negSub_appleState_eq_conj_diagonal, fruitState_eq_conj_diagonal, hconj, hconj, target_diag]
  congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Section 5.2 conversational negation equation under `phaser`**
(`sections/5-ConversationalNegation.tex`, line 43): because $\neg_{\mathrm{sub}}(\llbracket
\text{apple} \rrbracket)$ and $\llbracket \text{fruit} \rrbracket$ are simultaneously diagonal
in `U`, `phaser` produces
$\frac{1}{3}\llbracket \text{orange} \rrbracket + \frac{1}{6}\llbracket \text{fig} \rrbracket$. -/
theorem conversationalNegation_apple_fruit_phaser (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    conversationalNegation negSub phaser (appleState U) (fruitState U) =
      (1 / 3 : ℝ) • orangeState U + (1 / 6 : ℝ) • figState U := by
  rw [conversationalNegation_def, negSub_appleState_eq_conj_diagonal,
    fruitState_eq_conj_diagonal,
    phaser_eq_conj_diagonal_of_same_basis U ![0, 1, 1, 1] ![1 / 2, 1 / 3, 1 / 6, 0]
      (fun i ↦ by fin_cases i <;> norm_num),
    conj_diagonal_eq_sum_basisProjector, Fin.sum_univ_four]
  simp [orangeState, figState, map_inv₀, map_ofNat, RCLike.real_smul_eq_coe_smul (K := 𝕜)]

private lemma cfc_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) (f : ℝ → ℝ) (d : n → ℝ) :
    cfc f ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ d) *
        (U : Matrix n n 𝕜)ᴴ) =
      (U : Matrix n n 𝕜) * Matrix.diagonal (fun i ↦ (f (d i) : 𝕜)) *
        (U : Matrix n n 𝕜)ᴴ := by
  set M : Matrix n n 𝕜 :=
    (U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ d) * (U : Matrix n n 𝕜)ᴴ
  have hM : M.IsHermitian :=
    isHermitian_mul_mul_conjTranspose _
      (isHermitian_diagonal_iff.mpr fun i ↦ RCLike.conj_ofReal (d i))
  have hU₁ : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := Unitary.coe_star_mul_self U
  have hU₂ : (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hMU : M * (U : Matrix n n 𝕜) =
      (U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ d) := by
    simp only [M, Matrix.mul_assoc, hU₁, Matrix.mul_one]
  have hmulU : cfc f M * (U : Matrix n n 𝕜) =
      (U : Matrix n n 𝕜) * Matrix.diagonal (fun i ↦ (f (d i) : 𝕜)) := by
    ext i k
    let v : n → 𝕜 := fun r ↦ (U : Matrix n n 𝕜) r k
    have hv : M *ᵥ v = (d k : 𝕜) • v := by
      ext r
      rw [show (M *ᵥ v) r = (M * (U : Matrix n n 𝕜)) r k from rfl, hMU, Matrix.mul_diagonal]
      simp [v, mul_comm]
    rw [show (cfc f M * (U : Matrix n n 𝕜)) i k = (cfc f M *ᵥ v) i from rfl,
      congrFun (cfc_mulVec_of_mulVec_eq hM f hv) i, Matrix.mul_diagonal]
    simp [v, mul_comm]
  calc cfc f M
      = cfc f M * ((U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ) := by rw [hU₂, Matrix.mul_one]
    _ = (cfc f M * (U : Matrix n n 𝕜)) * (U : Matrix n n 𝕜)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n 𝕜) * Matrix.diagonal (fun i ↦ (f (d i) : 𝕜)) *
          (U : Matrix n n 𝕜)ᴴ := by rw [hmulU]

private lemma trace_basisProjector {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) (k : n) :
    (basisProjector U k).trace = 1 := by
  have hU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := Unitary.coe_star_mul_self U
  rw [basisProjector_def, trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal]
  simp

private lemma eigenspaceProjector_fruitState (U : Matrix.unitaryGroup (Fin 4) 𝕜) (k : Fin 4) :
    eigenspaceProjector (fruitState U) (fruitEigenvalues k) = basisProjector U k := by
  rw [eigenspaceProjector_def, fruitState_eq_conj_diagonal]
  change cfc (fun t : ℝ ↦ if t = fruitEigenvalues k then (1 : ℝ) else 0)
    ((U : Matrix (Fin 4) (Fin 4) 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ fruitEigenvalues) *
      (U : Matrix (Fin 4) (Fin 4) 𝕜)ᴴ) = basisProjector U k
  rw [cfc_conj_diagonal, basisProjector_def]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; by_cases hik : i = k <;> simp [hik, fruitEigenvalues_injective.eq_iff]
  · simp [diagonal_apply_ne _ hij]

private lemma fruitState_spectrum_eq (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    let hF := (isNormalizedDensity_fruitState U).1.1
    Finset.image hF.eigenvalues Finset.univ = Finset.image fruitEigenvalues Finset.univ ∧
      Function.Injective hF.eigenvalues := by
  intro hF
  have hex : ∀ k : Fin 4, ∃ i : Fin 4, hF.eigenvalues i = fruitEigenvalues k := by
    intro k
    have htr : ((Finset.univ.filter (fun i : Fin 4 ↦
        hF.eigenvalues i = fruitEigenvalues k)).card : 𝕜) = 1 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      calc ∑ _i ∈ Finset.univ.filter (fun i : Fin 4 ↦
              hF.eigenvalues i = fruitEigenvalues k), ((1 : ℕ) : 𝕜)
          = ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦
              hF.eigenvalues i = fruitEigenvalues k), (eigenProjector hF i).trace :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Nat.cast_one, eigenProjector_def, trace_basisProjector]
        _ = (eigenspaceProjector (fruitState U) (fruitEigenvalues k)).trace := by
            rw [eigenspaceProjector_eq_sum_eigenProjector hF, trace_sum]
        _ = 1 := by rw [eigenspaceProjector_fruitState, trace_basisProjector]
    have hne : (Finset.univ.filter (fun i : Fin 4 ↦
        hF.eigenvalues i = fruitEigenvalues k)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero] at htr
      exact zero_ne_one htr
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hsub : Finset.image fruitEigenvalues Finset.univ ⊆
      Finset.image hF.eigenvalues Finset.univ :=
    Finset.image_subset_iff.mpr fun k _ ↦
      let ⟨i, hi⟩ := hex k; Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  have himg : Finset.image hF.eigenvalues Finset.univ =
      Finset.image fruitEigenvalues Finset.univ :=
    (Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_le.trans_eq
        (Finset.card_image_of_injective _ fruitEigenvalues_injective).symm)).symm
  have hcard : (Finset.image hF.eigenvalues Finset.univ).card =
      (Finset.univ : Finset (Fin 4)).card := by
    rw [himg, Finset.card_image_of_injective _ fruitEigenvalues_injective]
  exact ⟨himg, fun i j hij ↦
    (Finset.card_image_iff.mp hcard) (Finset.mem_univ i) (Finset.mem_univ j) hij⟩

/-- **Section 5.2 conversational negation equation under canonical `fuzzSpectral`**
(`sections/5-ConversationalNegation.tex`, line 43): because the four eigenvalues $1/2, 1/3,
1/6, 0$ of $\llbracket \text{fruit} \rrbracket$ are distinct, its distinct-eigenspace projectors
equal `appleState U`, `orangeState U`, `figState U`, and `movieState U`, yielding
$\frac{1}{3}\llbracket \text{orange} \rrbracket + \frac{1}{6}\llbracket \text{fig} \rrbracket$. -/
theorem conversationalNegation_apple_fruit_fuzzSpectral (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    fuzzSpectral (negSub (appleState U)) (isNormalizedDensity_fruitState U).1.1 =
      (1 / 3 : ℝ) • orangeState U + (1 / 6 : ℝ) • figState U := by
  obtain ⟨himg, _⟩ := fruitState_spectrum_eq U
  rw [fuzzSpectral_def, himg, Finset.sum_image (fun i _ j _ h ↦ fruitEigenvalues_injective h)]
  simp_rw [eigenspaceProjector_fruitState]
  have hsand (k : Fin 4) :
      basisProjector U k * negSub (appleState U) * basisProjector U k =
        if k = 0 then 0 else basisProjector U k := by
    rw [negSub_appleState, orangeState_def, figState_def, movieState_def,
      Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    fin_cases k <;> simp [basisProjector_mul_basisProjector]
  simp_rw [hsand, Fin.sum_univ_four]
  simp [fruitEigenvalues, orangeState, figState, map_inv₀, map_ofNat,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- **Section 5.2 conversational negation equation under eigenbasis `fuzz`**
(`sections/5-ConversationalNegation.tex`, line 43): because $\llbracket \text{fruit} \rrbracket$
has simple spectrum, `fuzz` in $\llbracket \text{fruit} \rrbracket$'s eigenbasis coincides with
`fuzzSpectral` and yields
$\frac{1}{3}\llbracket \text{orange} \rrbracket + \frac{1}{6}\llbracket \text{fig} \rrbracket$. -/
theorem conversationalNegation_apple_fruit_fuzz (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    fuzz (negSub (appleState U)) (isNormalizedDensity_fruitState U).1.1 =
      (1 / 3 : ℝ) • orangeState U + (1 / 6 : ℝ) • figState U := by
  rw [← fuzzSpectral_eq_fuzz_of_injective _ _ (fruitState_spectrum_eq U).2]
  exact conversationalNegation_apple_fruit_fuzzSpectral U

/-- **Section 5.2 conversational negation equation under eigenbasis `spider`**
(`sections/5-ConversationalNegation.tex`, line 43): composing $\neg_{\mathrm{sub}}(\llbracket
\text{apple} \rrbracket)$ with $\llbracket \text{fruit} \rrbracket$ via `spider` in the
eigenbasis of $\llbracket \text{fruit} \rrbracket$ yields
$\frac{1}{3}\llbracket \text{orange} \rrbracket + \frac{1}{6}\llbracket \text{fig} \rrbracket$. -/
theorem conversationalNegation_apple_fruit_spider (U : Matrix.unitaryGroup (Fin 4) 𝕜) :
    spider (negSub (appleState U)) (isNormalizedDensity_fruitState U).1.1 =
      (1 / 3 : ℝ) • orangeState U + (1 / 6 : ℝ) • figState U := by
  rw [spider_eq_fuzz]
  exact conversationalNegation_apple_fruit_fuzz U

end WorkedExample

/-! ### Section 6: Plausibility Rating Measures and Hypernym Context Weight Functions -/

section ExperimentsAndWeights

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

/-- **Trace similarity** $\mathrm{Tr}(A B) / (\|A\|_F \|B\|_F)$, the density operator analog of
cosine similarity for vectors used as a plausibility rating measure in Section 6.2 (line 19). -/
def traceSimilarity (A B : Matrix n n 𝕜) : ℝ :=
  RCLike.re (A * B).trace / (‖A‖ * ‖B‖)

/-- Definitional expansion of `traceSimilarity`. -/
theorem traceSimilarity_def (A B : Matrix n n 𝕜) :
    traceSimilarity A B = RCLike.re (A * B).trace / (‖A‖ * ‖B‖) := by rfl

/-- Trace similarity is symmetric: $\mathrm{traceSimilarity}(A, B) =
\mathrm{traceSimilarity}(B, A)$. -/
theorem traceSimilarity_comm (A B : Matrix n n 𝕜) :
    traceSimilarity A B = traceSimilarity B A := by
  rw [traceSimilarity_def, traceSimilarity_def, trace_mul_comm, mul_comm ‖A‖ ‖B‖]

/-- For any nonzero Hermitian matrix $A$, $\mathrm{traceSimilarity}(A, A) = 1$. -/
theorem traceSimilarity_self {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hne : A ≠ 0) :
    traceSimilarity A A = 1 := by
  rw [traceSimilarity_def]
  have htr : RCLike.re (A * A).trace = ‖A‖ * ‖A‖ := by
    have h1 : A * A = A * Aᴴ := by rw [hA.eq]
    rw [h1, trace, frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.mul_self_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity),
      map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diag_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
      RCLike.ofReal_re, Real.rpow_two]
  rw [htr]
  have hnorm : ‖A‖ * ‖A‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hne) (norm_ne_zero_iff.mpr hne)
  exact div_self hnorm

/-- For positive semidefinite matrices $A, B$, $\mathrm{traceSimilarity}(A, B) \ge 0$
(Section 6.2). -/
theorem traceSimilarity_nonneg {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ traceSimilarity A B := by
  classical
  rw [traceSimilarity_def]
  refine div_nonneg ?_ (mul_nonneg (norm_nonneg A) (norm_nonneg B))
  rw [← hB.trace_sqrt_mul_mul_sqrt A]
  exact (RCLike.nonneg_iff.mp (posSemidef_phaser hA B).trace_nonneg).1

private lemma re_trace_mul_le {A B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    RCLike.re (A * B).trace ≤ ‖A‖ * ‖B‖ := by
  have htr : RCLike.re (A * B).trace ≤ ∑ p : n × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    calc RCLike.re (A * B).trace
        ≤ ‖(A * B).trace‖ := (le_abs_self _).trans (RCLike.abs_re_le_norm _)
      _ = ‖∑ i : n, ∑ j : n, A i j * B j i‖ := by simp [Matrix.trace, Matrix.mul_apply]
      _ ≤ ∑ i : n, ∑ j : n, ‖A i j * B j i‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
      _ = ∑ i : n, ∑ j : n, ‖A i j‖ * ‖B i j‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hji : B j i = star (B i j) := by
            simpa [conjTranspose_apply] using (congrFun (congrFun hB.eq j) i).symm
          rw [norm_mul, hji, norm_star]
      _ = ∑ p : n × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ :=
          (Fintype.sum_prod_type' (fun i j ↦ ‖A i j‖ * ‖B i j‖)).symm
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (n × n))
    (fun p ↦ ‖A p.1 p.2‖) (fun p ↦ ‖B p.1 p.2‖)
  have hnorm (M : Matrix n n 𝕜) : √(∑ p : n × n, ‖M p.1 p.2‖ ^ 2) = ‖M‖ := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      (Fintype.sum_prod_type' (fun i j ↦ ‖M i j‖ ^ (2 : ℝ))).symm]
    simp_rw [Real.rpow_two]
  rw [hnorm A, hnorm B] at hcs
  exact htr.trans hcs

/-- Cauchy–Schwarz bound for trace similarity on Hermitian matrices:
$|\mathrm{traceSimilarity}(A, B)| \le 1$ (Section 6.2). -/
theorem abs_traceSimilarity_le_one {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |traceSimilarity A B| ≤ 1 := by
  rw [traceSimilarity_def, abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg B))]
  refine div_le_one_of_le₀ (abs_le.mpr ⟨?_, re_trace_mul_le hB⟩)
    (mul_nonneg (norm_nonneg A) (norm_nonneg B))
  have hle := re_trace_mul_le (A := B) hA.neg
  rw [Matrix.mul_neg, trace_neg, map_neg, trace_mul_comm, norm_neg, mul_comm ‖B‖ ‖A‖] at hle
  linarith

/-- For Hermitian matrices $A, B$, $\mathrm{traceSimilarity}(A, B) \in [-1, 1]$ (Section 6.2). -/
theorem traceSimilarity_mem_Icc_of_isHermitian {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceSimilarity A B ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_traceSimilarity_le_one hA hB)

/-- For positive semidefinite matrices $A, B$, $\mathrm{traceSimilarity}(A, B) \in [0, 1]$
(Section 6.2). -/
theorem traceSimilarity_mem_Icc_of_posSemidef {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    traceSimilarity A B ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨traceSimilarity_nonneg hA hB, (abs_le.mp (abs_traceSimilarity_le_one hA.1 hB.1)).2⟩

/-- **Polynomial hypernym weight function** $\mathtt{poly}_x(i) := (m - i)^x$
(`sections/6-Experiments.tex`, Section 6.3.4, Equation (18), line 63). -/
def polyWeight (x : ℝ) (m i : ℕ) : ℝ :=
  ((m : ℝ) - (i : ℝ)) ^ x

/-- Definitional expansion of `polyWeight`. -/
theorem polyWeight_def (x : ℝ) (m i : ℕ) :
    polyWeight x m i = ((m : ℝ) - (i : ℝ)) ^ x := by rfl

/-- **Exponential hypernym weight function** $\mathtt{exp}_x(i) := (1 + x/10)^{m - i}$
(`sections/6-Experiments.tex`, Section 6.3.4, Equation (19), line 64). -/
def expWeight (x : ℝ) (m i : ℕ) : ℝ :=
  (1 + x / 10) ^ ((m : ℝ) - (i : ℝ))

/-- Definitional expansion of `expWeight`. -/
theorem expWeight_def (x : ℝ) (m i : ℕ) :
    expWeight x m i = (1 + x / 10) ^ ((m : ℝ) - (i : ℝ)) := by rfl

/-- **Hyponymy-weighted hypernym weight function**
$\mathtt{hyp}_x(i) := (m - i)^{x/2} \kE(w, h_i)$
(`sections/6-Experiments.tex`, Section 6.3.4, Equation (20), line 65). -/
def hypWeight [DecidableEq n] (x : ℝ) (m i : ℕ) (w h_i : Matrix n n 𝕜) : ℝ :=
  ((m : ℝ) - (i : ℝ)) ^ (x / 2) * kE w h_i

/-- Definitional expansion of `hypWeight`. -/
theorem hypWeight_def [DecidableEq n] (x : ℝ) (m i : ℕ) (w h_i : Matrix n n 𝕜) :
    hypWeight x m i w h_i = ((m : ℝ) - (i : ℝ)) ^ (x / 2) * kE w h_i := by rfl

/-- For $i \le m$, `polyWeight x m i` is nonnegative. -/
theorem polyWeight_nonneg (x : ℝ) {m i : ℕ} (hi : i ≤ m) :
    0 ≤ polyWeight x m i :=
  Real.rpow_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi)) x

/-- For $x \ge 0$, `expWeight x m i` is strictly positive. -/
theorem expWeight_pos {x : ℝ} (hx : 0 ≤ x) (m i : ℕ) :
    0 < expWeight x m i :=
  Real.rpow_pos_of_pos (by linarith) _

/-- **Monotonicity of $\mathtt{poly}_x$ along the hypernym path** (Section 6.3.4, lines 61–63):
for $x \ge 0$ and $i + 1 \le m$, $\mathtt{poly}_x(i + 1) \le \mathtt{poly}_x(i)$. -/
theorem polyWeight_ge_succ {x : ℝ} (hx : 0 ≤ x) {m i : ℕ} (hi : i + 1 ≤ m) :
    polyWeight x m (i + 1) ≤ polyWeight x m i := by
  rw [polyWeight, polyWeight]
  refine Real.rpow_le_rpow ?_ ?_ hx
  · have hle : (i + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
    push_cast; linarith
  · push_cast; linarith

/-- **Monotonicity of $\mathtt{exp}_x$ along the hypernym path** (Section 6.3.4, lines 61–64):
for $x \ge 0$ and any $m, i \in \mathbb{N}$, $\mathtt{exp}_x(i + 1) \le \mathtt{exp}_x(i)$. -/
theorem expWeight_ge_succ {x : ℝ} (hx : 0 ≤ x) (m i : ℕ) :
    expWeight x m (i + 1) ≤ expWeight x m i := by
  rw [expWeight, expWeight]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  push_cast; linarith

/-- For $x \ge 0$, the finite sequence $i \mapsto \mathtt{poly}_x(i)$ satisfies
`IsDecreasingWeights` (Section 6.3.4, line 61). -/
theorem isDecreasingWeights_polyWeight {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    IsDecreasingWeights (fun i : Fin m ↦ polyWeight x m i.1) :=
  (isDecreasingWeights_iff_ge_succ _).mpr fun _i hi ↦ polyWeight_ge_succ hx hi.le

/-- For $x \ge 0$, the finite sequence $i \mapsto \mathtt{exp}_x(i)$ satisfies
`IsDecreasingWeights` (Section 6.3.4, line 61). -/
theorem isDecreasingWeights_expWeight {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    IsDecreasingWeights (fun i : Fin m ↦ expWeight x m i.1) :=
  (isDecreasingWeights_iff_ge_succ _).mpr fun i _ ↦ expWeight_ge_succ hx m i

/-- At $x = 0$, $\mathtt{poly}_0(i) = 1$, $\mathtt{exp}_0(i) = 1$, and
$\mathtt{hyp}_0(i) = \kE(w, h_i)$, recovering pure density-matrix entailment weighting without
WordNet hypernym distance (Section 6.3.4, line 68). -/
@[simp]
theorem polyWeight_zero (m i : ℕ) : polyWeight 0 m i = 1 :=
  Real.rpow_zero _

@[simp]
theorem expWeight_zero (m i : ℕ) : expWeight 0 m i = 1 := by
  simp [expWeight]

@[simp]
theorem hypWeight_zero [DecidableEq n] (m i : ℕ) (w h_i : Matrix n n 𝕜) :
    hypWeight 0 m i w h_i = kE w h_i := by
  simp [hypWeight]

end ExperimentsAndWeights

end Papers.arxiv_2105_05748
