module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Soncodi, "Automorphisms of the
   Lattice of Classical Modal Logics", arXiv:2103.12709v1, https://arxiv.org/abs/2103.12709,
   DOI: https://doi.org/10.1007/s11225-015-9638-8. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12709.DCFMinterms

/-!
# Graded Scott–Montague Models and Lindenbaum–Tarski Modal Contexts $\mathbf{E}[v, d]$

Recursive Disjunctive Canonical Form (DCF) conversion `dcfOf`, the graded Scott–Montague
neighborhood model separating all DCF minmatrices of context $(v, d)$, uniqueness of DCFs up to
$\mathbf{E}$-equiprovability, and the finite Lindenbaum–Tarski Boolean algebra $\mathbf{E}[v, d]$
(`ModalContextE v d`) of $\mathbf{E}$-equiprovability classes in $\mathcal{F}(v, d)$, formalized
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_12709.dcfOf`, `Papers.arxiv_2103_12709.mem_dcfOf_evalMinterm`,
  `Papers.arxiv_2103_12709.equiv_dcfMinmatrixFormula_dcfOf`: recursive DCF conversion mapping
  every formula in $\mathcal{F}(v, d)$ to an $\mathbf{E}$-equiprovable DCF minmatrix.
- `Papers.arxiv_2103_12709.GradedWorld`, `Papers.arxiv_2103_12709.gradedMintermSet`,
  `Papers.arxiv_2103_12709.gradedMinmatrixSet`,
  `Papers.arxiv_2103_12709.gradedMinmatrixSet_inj`,
  `Papers.arxiv_2103_12709.gradedMinmatrixSet_eq_iff_promoteIter`,
  `Papers.arxiv_2103_12709.gradedNbhd`, `Papers.arxiv_2103_12709.gradedVal`,
  `Papers.arxiv_2103_12709.smTruthSet_dcfMinterm_graded`,
  `Papers.arxiv_2103_12709.smTruthSet_dcfMinmatrixFormula_graded`,
  `Papers.arxiv_2103_12709.exists_smSatisfies_dcfMinterm`,
  `Papers.arxiv_2103_12709.dcfMinmatrixFormula_mem_bot_iff`,
  `Papers.arxiv_2103_12709.equiv_dcfMinmatrixFormula_iff`,
  `Papers.arxiv_2103_12709.dcfOf_eq_iff_equiv`,
  `Papers.arxiv_2103_12709.dcfOf_succ_eq_dcfPromote`: graded neighborhood model construction,
  truth-set identity, satisfiability of every DCF minterm, theoremhood and uniqueness of DCF
  representations, and compatibility of `dcfOf` with `dcfPromote`.
- `Papers.arxiv_2103_12709.contextSetoidE`, `Papers.arxiv_2103_12709.ModalContextE`,
  `Papers.arxiv_2103_12709.ModalContextE.ofFormula`,
  `Papers.arxiv_2103_12709.ModalContextE.toFinset`,
  `Papers.arxiv_2103_12709.ModalContextE.ofFinset`,
  `Papers.arxiv_2103_12709.ModalContextE.ofMinterm`,
  `Papers.arxiv_2103_12709.ModalContextE.card_modalContextE`,
  `Papers.arxiv_2103_12709.ModalContextE.dcfOrderIso`,
  `Papers.arxiv_2103_12709.ModalContextE.rep`,
  `Papers.arxiv_2103_12709.ModalContextE.promote`,
  `Papers.arxiv_2103_12709.ModalContextE.promote_injective`,
  `Papers.arxiv_2103_12709.ModalContextE.mem_bot_iff_ofFormula_eq_top`,
  `Papers.arxiv_2103_12709.ModalContextE.imp_mem_bot_tfae`,
  `Papers.arxiv_2103_12709.ModalContextE.imp_mem_bot_iff_le`,
  `Papers.arxiv_2103_12709.ModalContextE.biff_mem_bot_tfae`,
  `Papers.arxiv_2103_12709.ModalContextE.biff_mem_bot_iff_eq`: the finite Boolean algebra
  $\mathbf{E}[v, d]$, its order isomorphism with `Finset (DCFMinterm v d)`, canonical DCF
  representatives, injective context promotion, and provable implication/bi-implication criteria.

## Source correspondence

Formalizes Section 2 (Theorem 1, Properties C1–C2, *Modal contexts*, and Equations
``–``, pp. 5–7) of Adrian Soncodi, *Automorphisms of the
Lattice of Classical Modal Logics*, *Studia Logica* 104 (2015),
`ModLogicE-arx-3.tex` (`arXiv:2103.12709v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_12709

open ModalLogic

/-! ### Recursive Conversion of Bounded Modal Formulas into DCF Minmatrices -/

section DCFConversion

/-- Recursive DCF conversion mapping any modal formula $\varphi$ to its DCF minmatrix in context
$(v, d)$. -/
def dcfOf (v : ℕ) : (d : ℕ) → ModalFormula ℕ → Finset (DCFMinterm v d)
  | _, .top => Finset.univ
  | _, .bot => ∅
  | _, .var k => if hk : k < v then Finset.univ.filter fun μ ↦ μ.vars ⟨k, hk⟩ = true else ∅
  | d, .and φ ψ => dcfOf v d φ ∩ dcfOf v d ψ
  | d, .or φ ψ => dcfOf v d φ ∪ dcfOf v d ψ
  | d, .neg φ => (dcfOf v d φ)ᶜ
  | 0, .dia _ => ∅
  | d + 1, .dia φ => Finset.univ.filter fun μ ↦ μ.modals (dcfOf v d φ) = true
  | 0, .box _ => ∅
  | d + 1, .box φ => (Finset.univ.filter fun μ ↦ μ.modals (dcfOf v d φ)ᶜ = true)ᶜ

@[simp, grind =] theorem dcfOf_top (v d : ℕ) : dcfOf v d .top = Finset.univ := by rfl
@[simp, grind =] theorem dcfOf_bot (v d : ℕ) : dcfOf v d .bot = ∅ := by rfl
theorem dcfOf_var_of_lt {v d k : ℕ} (hk : k < v) :
    dcfOf v d (.var k) = Finset.univ.filter fun μ ↦ μ.vars ⟨k, hk⟩ = true := by
  unfold dcfOf; simp [hk]
theorem dcfOf_var_of_not_lt {v d k : ℕ} (hk : ¬ k < v) : dcfOf v d (.var k) = ∅ := by
  unfold dcfOf; simp [hk]
@[simp, grind =] theorem dcfOf_and (v d : ℕ) (φ ψ : ModalFormula ℕ) :
    dcfOf v d (φ.and ψ) = dcfOf v d φ ∩ dcfOf v d ψ := by rfl
@[simp, grind =] theorem dcfOf_or (v d : ℕ) (φ ψ : ModalFormula ℕ) :
    dcfOf v d (φ.or ψ) = dcfOf v d φ ∪ dcfOf v d ψ := by rfl
@[simp, grind =] theorem dcfOf_neg (v d : ℕ) (φ : ModalFormula ℕ) :
    dcfOf v d φ.neg = (dcfOf v d φ)ᶜ := by rfl
@[simp, grind =] theorem dcfOf_imp (v d : ℕ) (φ ψ : ModalFormula ℕ) :
    dcfOf v d (φ.imp ψ) = (dcfOf v d φ)ᶜ ∪ dcfOf v d ψ := by rfl
@[simp, grind =] theorem dcfOf_dia_zero (v : ℕ) (φ : ModalFormula ℕ) :
    dcfOf v 0 φ.dia = ∅ := by rfl
@[simp, grind =] theorem dcfOf_dia_succ (v d : ℕ) (φ : ModalFormula ℕ) :
    dcfOf v (d + 1) φ.dia = Finset.univ.filter fun μ ↦ μ.modals (dcfOf v d φ) = true := by rfl
@[simp, grind =] theorem dcfOf_box_zero (v : ℕ) (φ : ModalFormula ℕ) :
    dcfOf v 0 φ.box = ∅ := by rfl
@[simp, grind =] theorem dcfOf_box_succ (v d : ℕ) (φ : ModalFormula ℕ) :
    dcfOf v (d + 1) φ.box = (Finset.univ.filter fun μ ↦ μ.modals (dcfOf v d φ)ᶜ = true)ᶜ := by
  rfl

/-- For every formula $\varphi \in \mathcal{F}(v, d)$ and every Scott–Montague neighborhood model
$(W, N, V)$, `evalMinterm d N V w ∈ dcfOf v d φ` holds if and only if
$(N, V), w \models_{\mathrm{sm}} \varphi$. -/
theorem mem_dcfOf_evalMinterm {v d : ℕ} {φ : ModalFormula ℕ} (hφ : InContext v d φ)
    {W : Type*} (N : W → Set (Set W)) (V : ℕ → Set W) (w : W) :
    evalMinterm d N V w ∈ dcfOf v d φ ↔ φ.SmSatisfies N V w := by
  induction φ generalizing d w with
  | top => simp
  | bot => simp
  | var k => rw [dcfOf_var_of_lt (inContext_var.mp hφ)]; simp
  | and ψ χ ih₁ ih₂ =>
    obtain ⟨hψ, hχ⟩ := inContext_and.mp hφ; simp [ih₁ hψ w, ih₂ hχ w]
  | or ψ χ ih₁ ih₂ =>
    obtain ⟨hψ, hχ⟩ := inContext_or.mp hφ; simp [ih₁ hψ w, ih₂ hχ w]
  | neg ψ ih => simp [ih (inContext_neg.mp hφ) w]
  | dia ψ ih =>
    cases d with
    | zero => exact False.elim (not_inContext_dia_zero hφ)
    | succ d =>
      have hψ : InContext v d ψ := inContext_dia_succ.mp hφ
      have hset : {u : W | evalMinterm d N V u ∈ dcfOf v d ψ} = ψ.smTruthSet N V :=
        Set.ext fun u ↦ (ih hψ u).trans ModalFormula.smSatisfies_iff
      simp [hset]
  | box ψ ih =>
    cases d with
    | zero => exact False.elim (not_inContext_box_zero hφ)
    | succ d =>
      classical
      have hψ : InContext v d ψ := inContext_box_succ.mp hφ
      have hset : {u : W | evalMinterm d N V u ∈ (dcfOf v d ψ)ᶜ}ᶜ = ψ.smTruthSet N V := by
        ext u; simp [ih hψ u, ModalFormula.smSatisfies_iff]
      rw [dcfOf_box_succ, Finset.mem_compl, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, modals_evalMinterm_eq_true_iff, hset, not_not,
        ModalFormula.smSatisfies_box]

/-- Every formula $\varphi \in \mathcal{F}(v, d)$ is $\mathbf{E}$-equiprovable to the DCF minmatrix
formula of `dcfOf v d φ`. -/
theorem equiv_dcfMinmatrixFormula_dcfOf {v d : ℕ} {φ : ModalFormula ℕ} (hφ : InContext v d φ) :
    (⊥ : ClassicalModalLogic ℕ).Equiv φ (dcfMinmatrixFormula (dcfOf v d φ)) := by
  rw [equiv_bot_iff_smSatisfies]; intro W N V w
  rw [smSatisfies_dcfMinmatrixFormula, mem_dcfOf_evalMinterm hφ]

end DCFConversion

/-! ### Graded Scott–Montague Neighborhood Model and Uniqueness of Canonical Forms -/

section GradedModel

/-- World carrier $W = \bigsqcup_{0 \le i \le d} \mathrm{DCFMinterm}(v, i)$ of the graded
neighborhood model for context $(v, d)$. -/
abbrev GradedWorld (v d : ℕ) : Type := Σ i : Fin (d + 1), DCFMinterm v i.val

/-- Canonical level-$i$ minterm associated to a graded world $w \in \mathrm{GradedWorld}(v, d)$:
the level-$i$ ancestor of $w$ when $i \le w.1$, and the special level-$i$ descendant of $w$ when
$w.1 < i$. -/
def gradedEvalAt {v d : ℕ} (i : ℕ) (w : GradedWorld v d) : DCFMinterm v i :=
  if h : i ≤ w.1.val then w.2.ancestor h else w.2.specialDescendant (Nat.le_of_not_ge h)

lemma gradedEvalAt_def {v d : ℕ} (i : ℕ) (w : GradedWorld v d) :
    gradedEvalAt i w =
      if h : i ≤ w.1.val then w.2.ancestor h else w.2.specialDescendant (Nat.le_of_not_ge h) := by
  rfl
lemma gradedEvalAt_of_le {v d i : ℕ} {w : GradedWorld v d} (h : i ≤ w.1.val) :
    gradedEvalAt i w = w.2.ancestor h := by rw [gradedEvalAt_def]; simp [h]
lemma gradedEvalAt_of_ge {v d i : ℕ} {w : GradedWorld v d} (h : w.1.val ≤ i) :
    gradedEvalAt i w = w.2.specialDescendant h := by
  by_cases hik : i ≤ w.1.val
  · rcases w with ⟨⟨k, hk⟩, ν⟩; cases Nat.le_antisymm hik h; rw [gradedEvalAt_def]; simp
  · rw [gradedEvalAt_def]; simp [hik]
@[simp] theorem gradedEvalAt_self {v d i : ℕ} (hi : i < d + 1) (μ : DCFMinterm v i) :
    gradedEvalAt i (⟨⟨i, hi⟩, μ⟩ : GradedWorld v d) = μ := by rw [gradedEvalAt_def]; simp

@[simp] theorem ancestor_gradedEvalAt {v d j i : ℕ} (h : j ≤ i) (w : GradedWorld v d) :
    (gradedEvalAt i w).ancestor h = gradedEvalAt j w := by
  by_cases hik : i ≤ w.1.val
  · rw [gradedEvalAt_of_le hik, gradedEvalAt_of_le (h.trans hik), DCFMinterm.ancestor_trans h hik]
  · have hki : w.1.val ≤ i := Nat.le_of_not_ge hik
    rw [gradedEvalAt_of_ge hki]
    by_cases hjk : j ≤ w.1.val
    · rw [gradedEvalAt_of_le hjk]
      have hdecomp : h = hjk.trans hki := Subsingleton.elim _ _
      rw [hdecomp, DCFMinterm.ancestor_trans hjk hki, DCFMinterm.ancestor_specialDescendant]
    · have hkj : w.1.val ≤ j := Nat.le_of_not_ge hjk
      rw [gradedEvalAt_of_ge hkj]
      have hdecomp : hki = hkj.trans h := Subsingleton.elim _ _
      rw [hdecomp, DCFMinterm.specialDescendant_trans hkj h, DCFMinterm.ancestor_specialDescendant]

/-- Target truth set $X(\mu) \subseteq \mathrm{GradedWorld}(v, d)$ of a level-$i$ DCF minterm
$\mu$ ($i \le d$) in the graded neighborhood model. -/
def gradedMintermSet {v d : ℕ} {i : ℕ} (_hi : i ≤ d) (μ : DCFMinterm v i) :
    Set (GradedWorld v d) :=
  {w | gradedEvalAt i w = μ}

lemma gradedMintermSet_def {v d i : ℕ} (hi : i ≤ d) (μ : DCFMinterm v i) :
    gradedMintermSet hi μ = {w | gradedEvalAt i w = μ} := by rfl
@[simp, grind =] theorem mem_gradedMintermSet_iff {v d i : ℕ} {hi : i ≤ d} {μ : DCFMinterm v i}
    {w : GradedWorld v d} : w ∈ gradedMintermSet hi μ ↔ gradedEvalAt i w = μ := by rfl

/-- Target truth set $X(\Phi) = \bigcup_{\mu \in \Phi} X(\mu)$ of a level-$i$ DCF minmatrix
$\Phi$ ($i \le d$) in the graded neighborhood model. -/
def gradedMinmatrixSet {v d : ℕ} {i : ℕ} (hi : i ≤ d) (Φ : Finset (DCFMinterm v i)) :
    Set (GradedWorld v d) :=
  ⋃ μ ∈ Φ, gradedMintermSet hi μ

lemma gradedMinmatrixSet_def {v d i : ℕ} (hi : i ≤ d) (Φ : Finset (DCFMinterm v i)) :
    gradedMinmatrixSet hi Φ = ⋃ μ ∈ Φ, gradedMintermSet hi μ := by rfl
@[simp, grind =] theorem mem_gradedMinmatrixSet_iff {v d i : ℕ} {hi : i ≤ d}
    {Φ : Finset (DCFMinterm v i)} {w : GradedWorld v d} :
    w ∈ gradedMinmatrixSet hi Φ ↔ gradedEvalAt i w ∈ Φ := by simp [gradedMinmatrixSet_def]

/-- Distinct DCF minmatrices at the same level $i \le d$ have distinct target truth sets in
`GradedWorld v d`. -/
@[simp, grind =] theorem gradedMinmatrixSet_inj {v d i : ℕ} {hi : i ≤ d}
    {Φ Ψ : Finset (DCFMinterm v i)} :
    gradedMinmatrixSet hi Φ = gradedMinmatrixSet hi Ψ ↔ Φ = Ψ := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext μ; simpa using Set.ext_iff.mp hEq ⟨⟨i, Nat.lt_succ_of_le hi⟩, μ⟩

theorem gradedMinmatrixSet_dcfPromoteIter {v d j i : ℕ} (hj : j ≤ d) (hi : i ≤ d) (h : j ≤ i)
    (Θ : Finset (DCFMinterm v j)) :
    gradedMinmatrixSet hi (dcfPromoteIter h Θ) = gradedMinmatrixSet hj Θ := by
  ext w; simp [ancestor_gradedEvalAt h w]

/-- A level-$i$ DCF minmatrix $\Phi$ and a level-$j$ DCF minmatrix $\Theta$ ($j \le i \le d$) have
equal target truth sets in `GradedWorld v d` if and only if $\Phi$ is the iterated promotion of
$\Theta$ to level $i$. -/
theorem gradedMinmatrixSet_eq_iff_promoteIter {v d j i : ℕ} {hj : j ≤ d} {hi : i ≤ d} (h : j ≤ i)
    {Φ : Finset (DCFMinterm v i)} {Θ : Finset (DCFMinterm v j)} :
    gradedMinmatrixSet hi Φ = gradedMinmatrixSet hj Θ ↔ Φ = dcfPromoteIter h Θ := by
  rw [← gradedMinmatrixSet_dcfPromoteIter hj hi h Θ, gradedMinmatrixSet_inj]

/-- Neighborhood function $N : \mathrm{GradedWorld}(v, d) \to \wp(\wp(\mathrm{GradedWorld}(v, d)))$
of the graded neighborhood model, excluding $\mathrm{GradedWorld}(v, d) \setminus X(\Phi)$ at a
level-$(m + 1)$ world $w_\nu$ precisely when $\nu.\mathrm{modals}(\Phi) = \mathrm{true}$. -/
def gradedNbhd (v d : ℕ) (w : GradedWorld v d) : Set (Set (GradedWorld v d)) :=
  match w with
  | ⟨⟨0, _⟩, _⟩ => Set.univ
  | ⟨⟨m + 1, hm⟩, ν⟩ =>
    let hm_le : m ≤ d := by omega
    {Y | ¬ ∃ Φ : Finset (DCFMinterm v m), ν.modals Φ = true ∧ Y = (gradedMinmatrixSet hm_le Φ)ᶜ}

lemma gradedNbhd_zero (v d : ℕ) (h₀ : 0 < d + 1) (μ : DCFMinterm v 0) :
    gradedNbhd v d ⟨⟨0, h₀⟩, μ⟩ = Set.univ := by rfl
lemma gradedNbhd_succ (v d m : ℕ) (hm : m + 1 < d + 1) (ν : DCFMinterm v (m + 1)) :
    gradedNbhd v d ⟨⟨m + 1, hm⟩, ν⟩ =
      {Y | ¬ ∃ Φ : Finset (DCFMinterm v m),
        ν.modals Φ = true ∧ Y = (gradedMinmatrixSet (by omega : m ≤ d) Φ)ᶜ} := by rfl

/-- Atomic valuation $V : \mathbb{N} \to \wp(\mathrm{GradedWorld}(v, d))$ of the graded
neighborhood model, matching each world's level-$0$ variable prefix on $k < v$. -/
def gradedVal (v d : ℕ) (k : ℕ) : Set (GradedWorld v d) :=
  if hk : k < v then {w | w.2.vars ⟨k, hk⟩ = true} else ∅

lemma gradedVal_def (v d k : ℕ) :
    gradedVal v d k = if hk : k < v then {w | w.2.vars ⟨k, hk⟩ = true} else ∅ := by rfl
@[simp] theorem mem_gradedVal_fin {v d : ℕ} (k : Fin v) (w : GradedWorld v d) :
    w ∈ gradedVal v d k.val ↔ w.2.vars k = true := by simp [gradedVal_def, k.isLt]

private lemma modals_specialDescendant_zero {v i : ℕ} (μ₀ : DCFMinterm v 0) (h : 0 ≤ i + 1)
    (Ψ : Finset (DCFMinterm v i)) : (μ₀.specialDescendant h).modals Ψ = false := by
  induction i with
  | zero =>
    rw [DCFMinterm.specialDescendant_succ le_rfl h, DCFMinterm.specialDescendant_rfl]
    exact DCFMinterm.modals_specialChild_zero μ₀ Ψ
  | succ i ih =>
    have h' : 0 ≤ i + 1 := Nat.zero_le _
    rw [DCFMinterm.specialDescendant_succ h' h, Bool.eq_false_iff]
    intro htrue
    obtain ⟨Φ, hΦ, -⟩ := (DCFMinterm.modals_specialChild_eq_true_iff _ Ψ).mp htrue
    exact Bool.noConfusion ((ih h' Φ).symm.trans hΦ)

private lemma modals_specialChild_specialDescendant_iff {v m i : ℕ} (ν : DCFMinterm v (m + 1))
    (hki : m + 1 ≤ i) (hmi : m ≤ i) (Ψ : Finset (DCFMinterm v i)) :
    (ν.specialDescendant hki).specialChild.modals Ψ = true ↔
      ∃ Φ : Finset (DCFMinterm v m), ν.modals Φ = true ∧ Ψ = dcfPromoteIter hmi Φ := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le hki with hEq | hlt
    · cases hEq
      rw [DCFMinterm.specialDescendant_rfl, DCFMinterm.modals_specialChild_eq_true_iff]
      simp only [dcfPromoteIter_one_step]
    · have hki' : m + 1 ≤ i := Nat.le_of_lt_succ hlt
      have hmi' : m ≤ i := Nat.le_of_succ_le hki'
      rw [DCFMinterm.specialDescendant_succ hki' hki, DCFMinterm.modals_specialChild_eq_true_iff]
      exact ⟨fun ⟨Θ, hΘ, hEq⟩ ↦
          let ⟨Φ, hΦ, hΘEq⟩ := (ih hki' hmi' Θ).mp hΘ
          ⟨Φ, hΦ, hEq.trans (hΘEq ▸ (dcfPromoteIter_succ hmi' hmi Φ).symm)⟩,
        fun ⟨Φ, hΦ, hEq⟩ ↦
          ⟨dcfPromoteIter hmi' Φ, (ih hki' hmi' _).mpr ⟨Φ, hΦ, rfl⟩,
            (dcfPromoteIter_succ hmi' hmi Φ).symm.trans hEq.symm |>.symm⟩⟩

/-- Semantic evaluation `evalMinterm i` at any world $w$ of the graded neighborhood model coincides
with `gradedEvalAt i w` for every $i \le d$. -/
theorem evalMinterm_graded_eq {v d i : ℕ} (hi : i ≤ d) (w : GradedWorld v d) :
    evalMinterm i (gradedNbhd v d) (gradedVal v d) w = gradedEvalAt i w := by
  induction i generalizing w with
  | zero =>
    refine DCFMinterm.ext_zero fun k ↦ ?_
    rw [Bool.eq_iff_iff, vars_evalMinterm_eq_true_iff, mem_gradedVal_fin,
      gradedEvalAt_of_le (Nat.zero_le w.1.val), DCFMinterm.vars_ancestor]
  | succ i ih =>
    have hi' : i ≤ d := Nat.le_of_succ_le hi
    have hset : ∀ Ψ : Finset (DCFMinterm v i),
        {u : GradedWorld v d | evalMinterm i (gradedNbhd v d) (gradedVal v d) u ∈ Ψ} =
          gradedMinmatrixSet hi' Ψ := fun Ψ ↦ Set.ext fun u ↦ by simp [ih hi' u]
    refine DCFMinterm.ext_succ (funext fun k ↦ ?_) (funext fun Ψ ↦ ?_)
    · rw [Bool.eq_iff_iff, vars_evalMinterm_eq_true_iff, mem_gradedVal_fin]
      by_cases hik : i + 1 ≤ w.1.val
      · rw [gradedEvalAt_of_le hik, DCFMinterm.vars_ancestor]
      · rw [gradedEvalAt_of_ge (Nat.le_of_not_ge hik), DCFMinterm.vars_specialDescendant]
    · rw [Bool.eq_iff_iff, modals_evalMinterm_eq_true_iff, hset]
      rcases w with ⟨⟨k, hk⟩, ν⟩
      cases k with
      | zero =>
        have hz : (⟨⟨0, hk⟩, ν⟩ : GradedWorld v d).1.val ≤ i + 1 := Nat.zero_le _
        rw [gradedNbhd_zero, gradedEvalAt_of_ge hz, modals_specialDescendant_zero]; simp
      | succ m =>
        have hm_le : m ≤ d := by omega
        rw [gradedNbhd_succ, Set.mem_ofPred_eq, not_not]; simp only [compl_inj_iff]
        by_cases him : i ≤ m
        · have hik : i + 1 ≤ (⟨⟨m + 1, hk⟩, ν⟩ : GradedWorld v d).1.val :=
            Nat.add_le_add_right him 1
          rw [gradedEvalAt_of_le hik, DCFMinterm.modals_ancestor_succ him hik]
          exact ⟨fun ⟨Φ, hΦ, hEq⟩ ↦
              ((gradedMinmatrixSet_eq_iff_promoteIter (hj := hi') (hi := hm_le) him).mp hEq.symm) ▸
                hΦ,
            fun hΨ ↦ ⟨dcfPromoteIter him Ψ, hΨ,
              (gradedMinmatrixSet_dcfPromoteIter hi' hm_le him Ψ).symm⟩⟩
        · have hmi : m ≤ i := Nat.le_of_not_ge him
          have hki : m + 1 ≤ i := Nat.lt_of_not_ge him
          have hki' : (⟨⟨m + 1, hk⟩, ν⟩ : GradedWorld v d).1.val ≤ i + 1 := Nat.le_succ_of_le hki
          rw [gradedEvalAt_of_ge hki', DCFMinterm.specialDescendant_succ hki hki',
            modals_specialChild_specialDescendant_iff ν hki hmi Ψ]
          exact exists_congr fun _ ↦ and_congr_right fun _ ↦
            gradedMinmatrixSet_eq_iff_promoteIter (hj := hm_le) (hi := hi') hmi

/-- Graded Scott–Montague Truth Theorem: for every level $i \le d$ and every DCF minterm
$\mu \in \mathrm{DCFMinterm}(v, i)$, the Scott–Montague truth set of `μ.toFormula` in
`(gradedNbhd v d, gradedVal v d)` equals `gradedMintermSet hi μ`. -/
theorem smTruthSet_dcfMinterm_graded {v d i : ℕ} (hi : i ≤ d) (μ : DCFMinterm v i) :
    μ.toFormula.smTruthSet (gradedNbhd v d) (gradedVal v d) = gradedMintermSet hi μ := by
  ext w
  rw [← ModalFormula.smSatisfies_iff, smSatisfies_dcfMinterm_toFormula,
    evalMinterm_graded_eq hi w, mem_gradedMintermSet_iff]

/-- For every level $i \le d$ and DCF minmatrix $\Phi \subseteq \mathrm{DCFMinterm}(v, i)$, the
Scott–Montague truth set of `dcfMinmatrixFormula Φ` in `(gradedNbhd v d, gradedVal v d)` equals
`gradedMinmatrixSet hi Φ`. -/
theorem smTruthSet_dcfMinmatrixFormula_graded {v d i : ℕ} (hi : i ≤ d)
    (Φ : Finset (DCFMinterm v i)) :
    (dcfMinmatrixFormula Φ).smTruthSet (gradedNbhd v d) (gradedVal v d) =
      gradedMinmatrixSet hi Φ := by
  ext w
  rw [← ModalFormula.smSatisfies_iff, smSatisfies_dcfMinmatrixFormula,
    evalMinterm_graded_eq hi w, mem_gradedMinmatrixSet_iff]

/-- Every DCF minterm $\mu \in \mathrm{DCFMinterm}(v, d)$ is satisfied at its own world
`⟨⟨d, Nat.lt_succ_self d⟩, μ⟩` in the graded Scott–Montague neighborhood model
`(gradedNbhd v d, gradedVal v d)`. -/
theorem exists_smSatisfies_dcfMinterm {v d : ℕ} (μ : DCFMinterm v d) :
    μ.toFormula.SmSatisfies (gradedNbhd v d) (gradedVal v d) ⟨⟨d, Nat.lt_succ_self d⟩, μ⟩ := by
  rw [smSatisfies_dcfMinterm_toFormula, evalMinterm_graded_eq le_rfl, gradedEvalAt_self]

/-- Characterization of $\mathbf{E}$-theorems in Disjunctive Canonical Form: a DCF minmatrix
formula in context $(v, d)$ is a theorem of $\mathbf{E}$ (`⊥ : ClassicalModalLogic ℕ`) if and only
if it includes every DCF minterm of context $(v, d)$ (`Φ = Finset.univ`). -/
@[simp, grind =] theorem dcfMinmatrixFormula_mem_bot_iff {v d : ℕ}
    {Φ : Finset (DCFMinterm v d)} :
    dcfMinmatrixFormula Φ ∈ (⊥ : ClassicalModalLogic ℕ) ↔ Φ = Finset.univ := by
  rw [ClassicalModalLogic.mem_bot_iff_smValid, ModalFormula.smValid_iff]
  refine ⟨fun h ↦ Finset.eq_univ_iff_forall.mpr fun μ ↦ ?_, fun hEq W N V w ↦ ?_⟩
  · have hw := h (GradedWorld v d) (gradedNbhd v d) (gradedVal v d) ⟨⟨d, Nat.lt_succ_self d⟩, μ⟩
    rwa [smSatisfies_dcfMinmatrixFormula, evalMinterm_graded_eq le_rfl, gradedEvalAt_self] at hw
  · rw [hEq, smSatisfies_dcfMinmatrixFormula]; exact Finset.mem_univ _

/-- Uniqueness of Disjunctive Canonical Forms up to $\mathbf{E}$-equiprovability: two DCF minmatrix
formulas in context $(v, d)$ are $\mathbf{E}$-equiprovable if and only if their underlying minterm
sets are equal. -/
@[grind =] theorem equiv_dcfMinmatrixFormula_iff {v d : ℕ}
    {Φ Ψ : Finset (DCFMinterm v d)} :
    (⊥ : ClassicalModalLogic ℕ).Equiv (dcfMinmatrixFormula Φ) (dcfMinmatrixFormula Ψ) ↔ Φ = Ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ClassicalModalLogic.Equiv.refl _ _⟩
  ext μ
  have hw := equiv_bot_iff_smSatisfies.mp h (GradedWorld v d)
    (gradedNbhd v d) (gradedVal v d) ⟨⟨d, Nat.lt_succ_self d⟩, μ⟩
  simpa [evalMinterm_graded_eq le_rfl, gradedEvalAt_self] using hw

@[simp, grind =] theorem dcfOf_dcfMinmatrixFormula {v d : ℕ} (Φ : Finset (DCFMinterm v d)) :
    dcfOf v d (dcfMinmatrixFormula Φ) = Φ :=
  equiv_dcfMinmatrixFormula_iff.mp
    (equiv_dcfMinmatrixFormula_dcfOf (dcfMinmatrixFormula_inContext Φ)).symm

/-- Two formulas in $\mathcal{F}(v, d)$ have the same DCF minmatrix under `dcfOf v d` if and only
if they are $\mathbf{E}$-equiprovable. -/
theorem dcfOf_eq_iff_equiv {v d : ℕ} {φ ψ : ModalFormula ℕ} (hφ : InContext v d φ)
    (hψ : InContext v d ψ) :
    dcfOf v d φ = dcfOf v d ψ ↔ (⊥ : ClassicalModalLogic ℕ).Equiv φ ψ := by
  rw [← equiv_dcfMinmatrixFormula_iff]
  exact ⟨fun h ↦ (equiv_dcfMinmatrixFormula_dcfOf hφ).trans
      (h.trans (equiv_dcfMinmatrixFormula_dcfOf hψ).symm),
    fun h ↦ (equiv_dcfMinmatrixFormula_dcfOf hφ).symm.trans
      (h.trans (equiv_dcfMinmatrixFormula_dcfOf hψ))⟩

/-- Converting a formula $\varphi \in \mathcal{F}(v, d)$ at modal degree $d + 1$ coincides with
promoting its level-$d$ DCF minmatrix via `dcfPromote`. -/
theorem dcfOf_succ_eq_dcfPromote {v d : ℕ} {φ : ModalFormula ℕ} (hφ : InContext v d φ) :
    dcfOf v (d + 1) φ = dcfPromote (dcfOf v d φ) := by
  have hφ' : InContext v (d + 1) φ := hφ.mono le_rfl (Nat.le_succ d)
  exact equiv_dcfMinmatrixFormula_iff.mp ((equiv_dcfMinmatrixFormula_dcfOf hφ').symm.trans
    ((equiv_dcfMinmatrixFormula_dcfOf hφ).trans (equiv_dcfPromote (dcfOf v d φ))))

end GradedModel

/-! ### Lindenbaum–Tarski Modal Context Boolean Algebras $\mathbf{E}[v, d]$ -/

section ModalContextE

/-- Equivalence relation of $\mathbf{E}$-equiprovability on the subtype of modal formulas in
$\mathcal{F}(v, d)$. -/
def contextSetoidE (v d : ℕ) : Setoid {φ : ModalFormula ℕ // InContext v d φ} where
  r φ ψ := (⊥ : ClassicalModalLogic ℕ).Equiv φ.1 ψ.1
  iseqv := ⟨fun φ ↦ ClassicalModalLogic.Equiv.refl ⊥ φ.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp, grind =] theorem contextSetoidE_rel_iff {v d : ℕ}
    {φ ψ : {φ : ModalFormula ℕ // InContext v d φ}} :
    contextSetoidE v d φ ψ ↔ (⊥ : ClassicalModalLogic ℕ).Equiv φ.1 ψ.1 := by rfl

/-- Lindenbaum–Tarski modal context $\mathbf{E}[v, d] = \mathcal{F}(v, d) / {\equiv_{\mathbf{E}}}$
of $\mathbf{E}$-equiprovability classes of modal formulas in $\mathcal{F}(v, d)$. -/
@[expose]
def ModalContextE (v d : ℕ) : Type := Quotient (contextSetoidE v d)

namespace ModalContextE

/-- Quotient class $[\varphi] \in \mathbf{E}[v, d]$ of a modal formula $\varphi \in
\mathcal{F}(v, d)$. -/
def ofFormula {v d : ℕ} (φ : ModalFormula ℕ) (hφ : InContext v d φ) : ModalContextE v d :=
  Quotient.mk (contextSetoidE v d) ⟨φ, hφ⟩

lemma ofFormula_def {v d : ℕ} (φ : ModalFormula ℕ) (hφ : InContext v d φ) :
    ofFormula φ hφ = Quotient.mk (contextSetoidE v d) ⟨φ, hφ⟩ := by rfl
@[simp, grind =] theorem ofFormula_eq_iff {v d : ℕ} {φ ψ : ModalFormula ℕ}
    {hφ : InContext v d φ} {hψ : InContext v d ψ} :
    ofFormula φ hφ = ofFormula ψ hψ ↔ (⊥ : ClassicalModalLogic ℕ).Equiv φ ψ := Quotient.eq

/-- Quotient induction principle for `ModalContextE v d`. -/
theorem ind {v d : ℕ} {motive : ModalContextE v d → Prop}
    (h : ∀ (φ : ModalFormula ℕ) (hφ : InContext v d φ), motive (ofFormula φ hφ))
    (x : ModalContextE v d) : motive x :=
  Quotient.ind (fun ⟨φ, hφ⟩ ↦ h φ hφ) x

/-- Quotient lift combinator on `ModalContextE v d`. -/
def lift {v d : ℕ} {α : Sort*} (f : {φ : ModalFormula ℕ // InContext v d φ} → α)
    (hf : ∀ φ ψ, (⊥ : ClassicalModalLogic ℕ).Equiv φ.1 ψ.1 → f φ = f ψ)
    (x : ModalContextE v d) : α :=
  Quotient.lift f (fun φ ψ h ↦ hf φ ψ (contextSetoidE_rel_iff.mp h)) x

@[simp, grind =] theorem lift_ofFormula {v d : ℕ} {α : Sort*}
    (f : {φ : ModalFormula ℕ // InContext v d φ} → α)
    (hf : ∀ φ ψ, (⊥ : ClassicalModalLogic ℕ).Equiv φ.1 ψ.1 → f φ = f ψ)
    (φ : ModalFormula ℕ) (hφ : InContext v d φ) :
    lift f hf (ofFormula φ hφ) = f ⟨φ, hφ⟩ := by rfl

/-- Underlying DCF minmatrix (`Finset (DCFMinterm v d)`) of a modal context element in
$\mathbf{E}[v, d]$. -/
def toFinset {v d : ℕ} (x : ModalContextE v d) : Finset (DCFMinterm v d) :=
  Quotient.lift (fun φ ↦ dcfOf v d φ.1)
    (fun φ ψ h ↦ (dcfOf_eq_iff_equiv φ.2 ψ.2).mpr (contextSetoidE_rel_iff.mp h)) x

lemma toFinset_def {v d : ℕ} (x : ModalContextE v d) :
    x.toFinset = Quotient.lift (fun φ ↦ dcfOf v d φ.1)
      (fun φ ψ h ↦ (dcfOf_eq_iff_equiv φ.2 ψ.2).mpr (contextSetoidE_rel_iff.mp h)) x := by rfl
@[simp, grind =] theorem toFinset_ofFormula {v d : ℕ} (φ : ModalFormula ℕ)
    (hφ : InContext v d φ) : (ofFormula φ hφ).toFinset = dcfOf v d φ := by rfl

/-- Modal context element in $\mathbf{E}[v, d]$ associated to a DCF minmatrix
$\Phi \subseteq \mathrm{DCFMinterm}(v, d)$. -/
noncomputable def ofFinset {v d : ℕ} (Φ : Finset (DCFMinterm v d)) : ModalContextE v d :=
  ofFormula (dcfMinmatrixFormula Φ) (dcfMinmatrixFormula_inContext Φ)
lemma ofFinset_def {v d : ℕ} (Φ : Finset (DCFMinterm v d)) :
    ofFinset Φ = ofFormula (dcfMinmatrixFormula Φ) (dcfMinmatrixFormula_inContext Φ) := by rfl
/-- Singleton minterm element $[\{\mu\}] \in \mathbf{E}[v, d]$ associated to a DCF minterm $\mu$. -/
noncomputable def ofMinterm {v d : ℕ} (μ : DCFMinterm v d) : ModalContextE v d := ofFinset {μ}
lemma ofMinterm_def {v d : ℕ} (μ : DCFMinterm v d) : ofMinterm μ = ofFinset {μ} := by rfl

@[simp, grind =] theorem toFinset_ofFinset {v d : ℕ} (Φ : Finset (DCFMinterm v d)) :
    (ofFinset Φ).toFinset = Φ := dcfOf_dcfMinmatrixFormula Φ
@[simp, grind =] theorem ofFinset_toFinset {v d : ℕ} (x : ModalContextE v d) :
    ofFinset x.toFinset = x := by
  induction x using ModalContextE.ind with
  | h φ hφ => exact ofFormula_eq_iff.mpr (equiv_dcfMinmatrixFormula_dcfOf hφ).symm
@[simp] theorem toFinset_ofMinterm {v d : ℕ} (μ : DCFMinterm v d) :
    (ofMinterm μ).toFinset = {μ} := toFinset_ofFinset {μ}
/-- `ModalContextE.toFinset` is injective. -/
theorem toFinset_injective {v d : ℕ} : Function.Injective (@toFinset v d) :=
  Function.LeftInverse.injective ofFinset_toFinset
/-- Extensionality for `ModalContextE v d` via underlying DCF minterm sets. -/
@[ext] theorem ext {v d : ℕ} {x y : ModalContextE v d} (h : x.toFinset = y.toFinset) : x = y :=
  toFinset_injective h
@[simp, grind =] theorem ofFinset_inj {v d : ℕ} {Φ Ψ : Finset (DCFMinterm v d)} :
    ofFinset Φ = ofFinset Ψ ↔ Φ = Ψ := (Function.LeftInverse.injective toFinset_ofFinset).eq_iff

theorem ofMinterm_eq_ofFormula {v d : ℕ} (μ : DCFMinterm v d) :
    ofMinterm μ = ofFormula μ.toFormula μ.toFormula_inContext := by
  ext ν
  have hw := mem_dcfOf_evalMinterm μ.toFormula_inContext (gradedNbhd v d) (gradedVal v d)
    ⟨⟨d, Nat.lt_succ_self d⟩, ν⟩
  simpa [evalMinterm_graded_eq le_rfl, gradedEvalAt_self] using hw.symm

/-- Decidable equality instance on `ModalContextE v d`. -/
instance instDecidableEq (v d : ℕ) : DecidableEq (ModalContextE v d) :=
  fun x y ↦ decidable_of_iff (x.toFinset = y.toFinset) toFinset_injective.eq_iff
/-- Equivalence between `ModalContextE v d` and `Finset (DCFMinterm v d)`. -/
noncomputable def equivFinset (v d : ℕ) : ModalContextE v d ≃ Finset (DCFMinterm v d) :=
  ⟨toFinset, ofFinset, ofFinset_toFinset, toFinset_ofFinset⟩
@[simp, grind =] theorem equivFinset_apply {v d : ℕ} (x : ModalContextE v d) :
    equivFinset v d x = x.toFinset := by rfl
@[simp, grind =] theorem equivFinset_symm_apply {v d : ℕ} (Φ : Finset (DCFMinterm v d)) :
    (equivFinset v d).symm Φ = ofFinset Φ := by rfl
/-- Finite enumeration instance on `ModalContextE v d`. -/
noncomputable instance instFintype (v d : ℕ) : Fintype (ModalContextE v d) :=
  Fintype.ofEquiv (Finset (DCFMinterm v d)) (equivFinset v d).symm
/-- Cardinality of the modal context $\mathbf{E}[v, d]$ equals $2^{|\mathrm{DCFMinterm}(v, d)|}$. -/
theorem card_modalContextE (v d : ℕ) :
    Fintype.card (ModalContextE v d) = 2 ^ Fintype.card (DCFMinterm v d) := by
  rw [Fintype.card_congr (equivFinset v d), Fintype.card_finset]

/-- Lindenbaum–Tarski Boolean algebra structure on `ModalContextE v d`, lifted directly from
modal formula connectives and ordered by minterm inclusion. -/
instance instBooleanAlgebra (v d : ℕ) : BooleanAlgebra (ModalContextE v d) where
  le x y := x.toFinset ⊆ y.toFinset
  lt x y := x.toFinset ⊂ y.toFinset
  le_refl x := Finset.Subset.refl x.toFinset
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  lt_iff_le_not_ge x y := @lt_iff_le_not_ge (Finset (DCFMinterm v d)) _ x.toFinset y.toFinset
  le_antisymm _ _ h₁ h₂ := ext (Finset.Subset.antisymm h₁ h₂)
  sup := Quotient.lift₂ (fun φ ψ ↦ ofFormula (φ.1.or ψ.1) (φ.2.or ψ.2))
    (fun _ _ _ _ h₁ h₂ ↦ ofFormula_eq_iff.mpr
      ((contextSetoidE_rel_iff.mp h₁).or (contextSetoidE_rel_iff.mp h₂)))
  inf := Quotient.lift₂ (fun φ ψ ↦ ofFormula (φ.1.and ψ.1) (φ.2.and ψ.2))
    (fun _ _ _ _ h₁ h₂ ↦ ofFormula_eq_iff.mpr
      ((contextSetoidE_rel_iff.mp h₁).and (contextSetoidE_rel_iff.mp h₂)))
  compl := Quotient.lift (fun φ ↦ ofFormula φ.1.neg φ.2.neg)
    (fun _ _ h ↦ ofFormula_eq_iff.mpr (contextSetoidE_rel_iff.mp h).neg)
  top := ofFormula .top (inContext_top v d)
  bot := ofFormula .bot (inContext_bot v d)
  le_sup_left x y := by
    induction x using ModalContextE.ind with | h _ _ =>
    induction y using ModalContextE.ind with | h _ _ => exact Finset.subset_union_left
  le_sup_right x y := by
    induction x using ModalContextE.ind with | h _ _ =>
    induction y using ModalContextE.ind with | h _ _ => exact Finset.subset_union_right
  sup_le x y z := by
    induction x using ModalContextE.ind with | h _ _ =>
    induction y using ModalContextE.ind with | h _ _ => exact Finset.union_subset
  inf_le_left x y := by
    induction x using ModalContextE.ind with | h _ _ =>
    induction y using ModalContextE.ind with | h _ _ => exact Finset.inter_subset_left
  inf_le_right x y := by
    induction x using ModalContextE.ind with | h _ _ =>
    induction y using ModalContextE.ind with | h _ _ => exact Finset.inter_subset_right
  le_inf x y z := by
    induction x using ModalContextE.ind with | h _ _ =>
    induction y using ModalContextE.ind with | h _ _ =>
    induction z using ModalContextE.ind with | h _ _ => exact Finset.subset_inter
  le_sup_inf x y z := by
    induction x using ModalContextE.ind with | h _ _ =>
    induction y using ModalContextE.ind with | h _ _ =>
    induction z using ModalContextE.ind with | h _ _ =>
    exact @le_sup_inf (Finset (DCFMinterm v d)) _ _ _ _
  inf_compl_le_bot x := by
    induction x using ModalContextE.ind with | h φ _ =>
    change dcfOf v d φ ∩ (dcfOf v d φ)ᶜ ⊆ ∅; simp
  top_le_sup_compl x := by
    induction x using ModalContextE.ind with | h φ _ =>
    change Finset.univ ⊆ dcfOf v d φ ∪ (dcfOf v d φ)ᶜ; simp
  le_top x := by exact Finset.subset_univ x.toFinset
  bot_le x := by exact Finset.empty_subset x.toFinset

/-- Default element $\top$ of `ModalContextE v d`. -/
instance instInhabited (v d : ℕ) : Inhabited (ModalContextE v d) := ⟨⊤⟩
@[simp, grind =] theorem toFinset_top (v d : ℕ) :
    (⊤ : ModalContextE v d).toFinset = Finset.univ := by rfl
@[simp, grind =] theorem toFinset_bot (v d : ℕ) : (⊥ : ModalContextE v d).toFinset = ∅ := by rfl
@[simp, grind =] theorem toFinset_sup {v d : ℕ} (x y : ModalContextE v d) :
    (x ⊔ y).toFinset = x.toFinset ∪ y.toFinset := by
  induction x using ModalContextE.ind with | h _ _ =>
  induction y using ModalContextE.ind with | h _ _ => rfl
@[simp, grind =] theorem toFinset_inf {v d : ℕ} (x y : ModalContextE v d) :
    (x ⊓ y).toFinset = x.toFinset ∩ y.toFinset := by
  induction x using ModalContextE.ind with | h _ _ =>
  induction y using ModalContextE.ind with | h _ _ => rfl
@[simp, grind =] theorem toFinset_compl {v d : ℕ} (x : ModalContextE v d) :
    xᶜ.toFinset = x.toFinsetᶜ := by
  induction x using ModalContextE.ind with | h _ _ => rfl
lemma le_iff_toFinset_subset {v d : ℕ} {x y : ModalContextE v d} :
    x ≤ y ↔ x.toFinset ⊆ y.toFinset := by rfl
@[simp, grind =] theorem toFinset_subset_toFinset_iff {v d : ℕ} {x y : ModalContextE v d} :
    x.toFinset ⊆ y.toFinset ↔ x ≤ y := by rfl

@[simp, grind =] theorem ofFormula_top {v d : ℕ} (h : InContext v d .top) :
    ofFormula .top h = (⊤ : ModalContextE v d) := by rfl
@[simp, grind =] theorem ofFormula_bot {v d : ℕ} (h : InContext v d .bot) :
    ofFormula .bot h = (⊥ : ModalContextE v d) := by rfl
@[simp, grind =] theorem ofFormula_or {v d : ℕ} (φ ψ : ModalFormula ℕ)
    (h : InContext v d (φ.or ψ)) :
    ofFormula (φ.or ψ) h = ofFormula φ (inContext_or.mp h).1 ⊔
      ofFormula ψ (inContext_or.mp h).2 := by rfl
@[simp, grind =] theorem ofFormula_and {v d : ℕ} (φ ψ : ModalFormula ℕ)
    (h : InContext v d (φ.and ψ)) :
    ofFormula (φ.and ψ) h = ofFormula φ (inContext_and.mp h).1 ⊓
      ofFormula ψ (inContext_and.mp h).2 := by rfl
@[simp, grind =] theorem ofFormula_neg {v d : ℕ} (φ : ModalFormula ℕ)
    (h : InContext v d φ.neg) :
    ofFormula φ.neg h = (ofFormula φ (inContext_neg.mp h))ᶜ := by rfl
@[simp, grind =] theorem ofFormula_imp {v d : ℕ} (φ ψ : ModalFormula ℕ)
    (h : InContext v d (φ.imp ψ)) :
    ofFormula (φ.imp ψ) h = (ofFormula φ (inContext_imp.mp h).1)ᶜ ⊔
      ofFormula ψ (inContext_imp.mp h).2 := by rfl

@[simp, grind =] theorem ofFinset_univ (v d : ℕ) :
    ofFinset (Finset.univ : Finset (DCFMinterm v d)) = ⊤ := by ext; simp
@[simp, grind =] theorem ofFinset_empty (v d : ℕ) :
    ofFinset (∅ : Finset (DCFMinterm v d)) = ⊥ := by ext; simp
@[simp, grind =] theorem ofFinset_union {v d : ℕ} (Φ Ψ : Finset (DCFMinterm v d)) :
    ofFinset (Φ ∪ Ψ) = ofFinset Φ ⊔ ofFinset Ψ := by ext; simp
@[simp, grind =] theorem ofFinset_inter {v d : ℕ} (Φ Ψ : Finset (DCFMinterm v d)) :
    ofFinset (Φ ∩ Ψ) = ofFinset Φ ⊓ ofFinset Ψ := by ext; simp
@[simp, grind =] theorem ofFinset_compl {v d : ℕ} (Φ : Finset (DCFMinterm v d)) :
    ofFinset Φᶜ = (ofFinset Φ)ᶜ := by ext; simp
@[simp, grind =] theorem ofFinset_le_ofFinset_iff {v d : ℕ} {Φ Ψ : Finset (DCFMinterm v d)} :
    ofFinset Φ ≤ ofFinset Ψ ↔ Φ ⊆ Ψ := by
  rw [le_iff_toFinset_subset, toFinset_ofFinset, toFinset_ofFinset]

/-- Canonical order isomorphism between the Lindenbaum–Tarski context Boolean algebra
`ModalContextE v d` and `Finset (DCFMinterm v d)` ordered by inclusion. -/
noncomputable def dcfOrderIso (v d : ℕ) : ModalContextE v d ≃o Finset (DCFMinterm v d) where
  toEquiv := equivFinset v d
  map_rel_iff' := by rfl
@[simp, grind =] theorem dcfOrderIso_apply {v d : ℕ} (x : ModalContextE v d) :
    dcfOrderIso v d x = x.toFinset := by rfl
@[simp, grind =] theorem dcfOrderIso_symm_apply {v d : ℕ} (Φ : Finset (DCFMinterm v d)) :
    (dcfOrderIso v d).symm Φ = ofFinset Φ := by rfl

/-- Canonical DCF representative formula `dcfMinmatrixFormula x.toFinset` of a modal context class
$x \in \mathbf{E}[v, d]$. -/
noncomputable def rep {v d : ℕ} (x : ModalContextE v d) : ModalFormula ℕ :=
  dcfMinmatrixFormula x.toFinset
lemma rep_def {v d : ℕ} (x : ModalContextE v d) :
    x.rep = dcfMinmatrixFormula x.toFinset := by rfl
/-- The canonical DCF representative `x.rep` belongs to $\mathcal{F}(v, d)$. -/
theorem rep_inContext {v d : ℕ} (x : ModalContextE v d) : InContext v d x.rep :=
  dcfMinmatrixFormula_inContext x.toFinset
@[simp, grind =] theorem ofFormula_rep {v d : ℕ} (x : ModalContextE v d) :
    ofFormula x.rep x.rep_inContext = x := ofFinset_toFinset x
@[simp] theorem dcfOf_rep {v d : ℕ} (x : ModalContextE v d) : dcfOf v d x.rep = x.toFinset :=
  dcfOf_dcfMinmatrixFormula x.toFinset

/-- Every formula $\varphi \in \mathcal{F}(v, d)$ is $\mathbf{E}$-equiprovable to the canonical
DCF representative of its class in `ModalContextE v d`. -/
theorem equiv_rep {v d : ℕ} {φ : ModalFormula ℕ} (hφ : InContext v d φ) :
    (⊥ : ClassicalModalLogic ℕ).Equiv φ (ofFormula φ hφ).rep :=
  equiv_dcfMinmatrixFormula_dcfOf hφ

/-- In every classical modal logic $L \in \mathrm{CExt}\mathbf{E}$, a formula $\varphi \in
\mathcal{F}(v, d)$ is a theorem of $L$ if and only if its canonical DCF representative
`(ofFormula φ hφ).rep` is a theorem of $L$. -/
theorem mem_logic_iff_rep_mem {v d : ℕ} (L : ClassicalModalLogic ℕ) {φ : ModalFormula ℕ}
    (hφ : InContext v d φ) : φ ∈ L ↔ (ofFormula φ hφ).rep ∈ L := by
  have heq : L.Equiv φ (ofFormula φ hφ).rep := equiv_of_bot (equiv_rep hφ) L
  exact ⟨heq.mp, heq.mpr⟩

/-- Context promotion embedding $\mathbf{E}[v, d] \to \mathbf{E}[v, d + 1]$ induced by the
inclusion $\mathcal{F}(v, d) \subseteq \mathcal{F}(v, d + 1)$. -/
def promote {v d : ℕ} (x : ModalContextE v d) : ModalContextE v (d + 1) :=
  Quotient.lift (fun φ ↦ ofFormula φ.1 (φ.2.mono le_rfl (Nat.le_succ d)))
    (fun _ _ h ↦ ofFormula_eq_iff.mpr (contextSetoidE_rel_iff.mp h)) x

lemma promote_def {v d : ℕ} (x : ModalContextE v d) :
    x.promote = Quotient.lift (fun φ ↦ ofFormula φ.1 (φ.2.mono le_rfl (Nat.le_succ d)))
      (fun _ _ h ↦ ofFormula_eq_iff.mpr (contextSetoidE_rel_iff.mp h)) x := by rfl
@[simp, grind =] theorem promote_ofFormula {v d : ℕ} (φ : ModalFormula ℕ)
    (hφ : InContext v d φ) :
    (ofFormula φ hφ).promote = ofFormula φ (hφ.mono le_rfl (Nat.le_succ d)) := by rfl
@[simp, grind =] theorem toFinset_promote {v d : ℕ} (x : ModalContextE v d) :
    x.promote.toFinset = dcfPromote x.toFinset := by
  induction x using ModalContextE.ind with | h _ hφ => exact dcfOf_succ_eq_dcfPromote hφ
@[simp, grind =] theorem promote_ofFinset {v d : ℕ} (Φ : Finset (DCFMinterm v d)) :
    (ofFinset Φ).promote = ofFinset (dcfPromote Φ) := by ext; simp

/-- Context promotion `ModalContextE.promote` is injective. -/
theorem promote_injective {v d : ℕ} : Function.Injective (@promote v d) :=
  fun _ _ h ↦ toFinset_injective (dcfPromote_injective (by simpa using congr_arg toFinset h))
@[simp, grind =] theorem promote_inj {v d : ℕ} {x y : ModalContextE v d} :
    x.promote = y.promote ↔ x = y := promote_injective.eq_iff
@[simp, grind =] theorem promote_le_promote_iff {v d : ℕ} {x y : ModalContextE v d} :
    x.promote ≤ y.promote ↔ x ≤ y := by
  rw [le_iff_toFinset_subset, le_iff_toFinset_subset, toFinset_promote, toFinset_promote,
    dcfPromote_subset_iff]
@[simp] theorem promote_top (v d : ℕ) : (⊤ : ModalContextE v d).promote = ⊤ := by rfl
@[simp] theorem promote_bot (v d : ℕ) : (⊥ : ModalContextE v d).promote = ⊥ := by rfl
@[simp] theorem promote_sup {v d : ℕ} (x y : ModalContextE v d) :
    (x ⊔ y).promote = x.promote ⊔ y.promote := by ext; simp
@[simp] theorem promote_inf {v d : ℕ} (x y : ModalContextE v d) :
    (x ⊓ y).promote = x.promote ⊓ y.promote := by ext; simp
@[simp] theorem promote_compl {v d : ℕ} (x : ModalContextE v d) :
    xᶜ.promote = x.promoteᶜ := by ext; simp

/-- A formula $\varphi \in \mathcal{F}(v, d)$ is a theorem of $\mathbf{E}$ if and only if its class
in `ModalContextE v d` equals $\top$. -/
theorem mem_bot_iff_ofFormula_eq_top {v d : ℕ} {φ : ModalFormula ℕ} (hφ : InContext v d φ) :
    φ ∈ (⊥ : ClassicalModalLogic ℕ) ↔ ofFormula φ hφ = ⊤ := by
  rw [mem_logic_iff_rep_mem ⊥ hφ, rep_def, dcfMinmatrixFormula_mem_bot_iff,
    ← toFinset_top v d, toFinset_injective.eq_iff]

/-- Equivalent characterizations of $\mathbf{E}$-provable implication $\vdash_{\mathbf{E}} \varphi
\to \psi$ for formulas $\varphi, \psi \in \mathcal{F}(v, d)$: theoremhood in $\mathbf{E}$,
equality $[\varphi \to \psi] = \top$ in $\mathbf{E}[v, d]$, inclusion of DCF minterm sets, and
the order inequality $[\varphi] \le [\psi]$ in $\mathbf{E}[v, d]$. -/
theorem imp_mem_bot_tfae {v d : ℕ} {φ ψ : ModalFormula ℕ} (hφ : InContext v d φ)
    (hψ : InContext v d ψ) :
    List.TFAE [φ.imp ψ ∈ (⊥ : ClassicalModalLogic ℕ),
      ofFormula (φ.imp ψ) (hφ.imp hψ) = ⊤,
      dcfOf v d φ ⊆ dcfOf v d ψ,
      ofFormula φ hφ ≤ ofFormula ψ hψ] := by
  have h12 := mem_bot_iff_ofFormula_eq_top (hφ.imp hψ)
  have h24 : ofFormula (φ.imp ψ) (hφ.imp hψ) = ⊤ ↔ ofFormula φ hφ ≤ ofFormula ψ hψ := by
    rw [ofFormula_imp, sup_comm _ _, ← himp_eq, himp_eq_top_iff]
  refine List.tfae_of_forall (b := ofFormula φ hφ ≤ ofFormula ψ hψ) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [h12.trans h24, h24, by rfl, Iff.rfl]

/-- For $\varphi, \psi \in \mathcal{F}(v, d)$, $\varphi \to \psi \in \mathbf{E}$ holds if and only
if $[\varphi] \le [\psi]$ in `ModalContextE v d`. -/
theorem imp_mem_bot_iff_le {v d : ℕ} {φ ψ : ModalFormula ℕ} (hφ : InContext v d φ)
    (hψ : InContext v d ψ) :
    φ.imp ψ ∈ (⊥ : ClassicalModalLogic ℕ) ↔ ofFormula φ hφ ≤ ofFormula ψ hψ :=
  (imp_mem_bot_tfae hφ hψ).out 1 4

/-- Equivalent characterizations of $\mathbf{E}$-provable bi-implication $\vdash_{\mathbf{E}}
\varphi \leftrightarrow \psi$ for formulas $\varphi, \psi \in \mathcal{F}(v, d)$: theoremhood in
$\mathbf{E}$, equality $[\varphi \leftrightarrow \psi] = \top$ in $\mathbf{E}[v, d]$, equality of
DCF minterm sets, and equality $[\varphi] = [\psi]$ in $\mathbf{E}[v, d]$. -/
theorem biff_mem_bot_tfae {v d : ℕ} {φ ψ : ModalFormula ℕ} (hφ : InContext v d φ)
    (hψ : InContext v d ψ) :
    List.TFAE [φ.biff ψ ∈ (⊥ : ClassicalModalLogic ℕ),
      ofFormula (φ.biff ψ) (hφ.biff hψ) = ⊤,
      dcfOf v d φ = dcfOf v d ψ,
      ofFormula φ hφ = ofFormula ψ hψ] := by
  have h12 := mem_bot_iff_ofFormula_eq_top (hφ.biff hψ)
  have h14 : φ.biff ψ ∈ (⊥ : ClassicalModalLogic ℕ) ↔ ofFormula φ hφ = ofFormula ψ hψ :=
    ofFormula_eq_iff.symm
  have h34 : dcfOf v d φ = dcfOf v d ψ ↔ ofFormula φ hφ = ofFormula ψ hψ :=
    ⟨fun h ↦ toFinset_injective h, congr_arg toFinset⟩
  refine List.tfae_of_forall (b := ofFormula φ hφ = ofFormula ψ hψ) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [h14, h12.symm.trans h14, h34, Iff.rfl]

/-- For $\varphi, \psi \in \mathcal{F}(v, d)$, $\varphi \leftrightarrow \psi \in \mathbf{E}$ holds
if and only if $[\varphi] = [\psi]$ in `ModalContextE v d`. -/
theorem biff_mem_bot_iff_eq {v d : ℕ} {φ ψ : ModalFormula ℕ} (hφ : InContext v d φ)
    (hψ : InContext v d ψ) :
    φ.biff ψ ∈ (⊥ : ClassicalModalLogic ℕ) ↔ ofFormula φ hφ = ofFormula ψ hψ :=
  (biff_mem_bot_tfae hφ hψ).out 1 4

end ModalContextE
end ModalContextE

end Papers.arxiv_2103_12709

end
