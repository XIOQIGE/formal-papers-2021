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

public import Papers.arxiv_2103_12709.ModalContexts
public import Papers.arxiv_2103_12709.PrimeURTables

/-!
# Context Automorphisms and Prime Uniform Replacement Minterm Permutations

Right monoid action of level-$1$ uniform replacements $\mathcal{R}(1)$ on the bounded
Lindenbaum–Tarski modal context Boolean algebras $\mathbf{E}[v, d]$, semantic preimage maps on
Disjunctive Canonical Form (DCF) minterms, primary $(\mathrm{W}, \mathrm{D}, \mathrm{C},
\mathrm{V})$ minterm labels, non-prime minterm partitions, prime uniform replacement permutations
of $\mathrm{DCFMinterm}(v, d)$, and induced Boolean lattice automorphisms of $\mathbf{E}[v, d]$,
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_12709.InContext.applyFormula`,
  `Papers.arxiv_2103_12709.InContext.applyFormula_eq_self_of_zero`,
  `Papers.arxiv_2103_12709.applyFormula_bindVar_of_inContext_zero`: preservation of
  $\mathcal{F}(v, d)$ under uniform replacements, pointwise fixation at modal degree $0$, and
  syntactic commutation with level-$0$ variable substitutions.
- `Papers.arxiv_2103_12709.ModalContextE.applyUR`,
  `Papers.arxiv_2103_12709.ModalContextE.applyUR_ofFormula`,
  `Papers.arxiv_2103_12709.ModalContextE.equiv_rep_applyUR`,
  `Papers.arxiv_2103_12709.ModalContextE.applyUR_one`,
  `Papers.arxiv_2103_12709.ModalContextE.applyUR_mul`,
  `Papers.arxiv_2103_12709.ModalContextE.applyUR_promote`,
  `Papers.arxiv_2103_12709.ModalContextE.applyUR_zero_eq_self`,
  `Papers.arxiv_2103_12709.ModalContextE.ofFormula_bindVar_applyUR`: right monoid action of
  `UniformReplacement` by Boolean algebra endomorphisms on `ModalContextE v d`.
- `Papers.arxiv_2103_12709.DCFMinterm.preimageUR`,
  `Papers.arxiv_2103_12709.evalMinterm_transformNbhd`,
  `Papers.arxiv_2103_12709.DCFMinterm.preimageUR_succ`,
  `Papers.arxiv_2103_12709.DCFMinterm.primaryLabel`,
  `Papers.arxiv_2103_12709.DCFMinterm.equivE01Atom`,
  `Papers.arxiv_2103_12709.ModalContextE.sup_univ_ofMinterm_applyUR`: dual minterm preimage map
  on `DCFMinterm v d`, recursive modal factor formula, primary $(\mathrm{W}, \mathrm{D},
  \mathrm{C}, \mathrm{V})$ labels, and minterm partition under arbitrary uniform replacements.
- `Papers.arxiv_2103_12709.DCFMinterm.primeUREquiv`,
  `Papers.arxiv_2103_12709.DCFMinterm.primeUREquiv_succ_injective`,
  `Papers.arxiv_2103_12709.ModalContextE.ofMinterm_applyUR_primeUR`,
  `Papers.arxiv_2103_12709.ModalContextE.equiv_bot_toFormula_applyFormula_primeUR`,
  `Papers.arxiv_2103_12709.ModalContextE.primeUROrderIso`,
  `Papers.arxiv_2103_12709.ModalContextE.primeUROrderIso_succ_injective`: prime uniform
  replacement permutations on DCF minterms and faithful induced Boolean lattice automorphisms of
  every positive-degree modal context $\mathbf{E}[v, d + 1]$.

## Source correspondence

Formalizes Section 4 (monoid action on $\mathbf{E}[v, d]$, primary labels, Theorem 12(a), equation
`(\ref{eq:OneMinterm})`, and Corollary 13, lines 1218–1221 and 1449–1557) of Adrian Soncodi,
*Automorphisms of the Lattice of Classical Modal Logics*, *Studia Logica* 104 (2015),
`ModLogicE-arx-3.tex` (`arXiv:2103.12709v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_12709

open ModalLogic

/-! ### Right Monoid Action of Uniform Replacements on $\mathbf{E}[v, d]$ and Minterm Preimages -/

section ContextActionAndMintermPreimage

namespace InContext

/-- Bounded modal contexts $\mathcal{F}(v, d)$ are closed under every level-$1$ uniform
replacement: if $\varphi \in \mathcal{F}(v, d)$, then $\varphi * \rho \in \mathcal{F}(v, d)$. -/
theorem applyFormula {v d : ℕ} {φ : ModalFormula ℕ} (hφ : InContext v d φ)
    (ρ : UniformReplacement) : InContext v d (ρ.applyFormula φ) := by
  rw [inContext_iff] at hφ ⊢
  exact ⟨fun k hk ↦ hφ.1 k (UniformReplacement.mem_varList_applyFormula hk),
    (ρ.modalDepth_applyFormula_le φ).trans hφ.2⟩

/-- Every formula in the degree-$0$ context $\mathcal{F}(v, 0)$ is fixed syntactically by every
uniform replacement. -/
theorem applyFormula_eq_self_of_zero {v : ℕ} {φ : ModalFormula ℕ} (hφ : InContext v 0 φ)
    (ρ : UniformReplacement) : ρ.applyFormula φ = φ :=
  ρ.applyFormula_eq_self_of_modalDepth_eq_zero (Nat.eq_zero_of_le_zero (inContext_iff.mp hφ).2)

end InContext

/-- Syntactic commutation of `UniformReplacement.applyFormula` with any simultaneous substitution
$\sigma$ mapping variables $< v$ into degree-$0$ formulas $\mathcal{F}(v', 0)$:
$(\varphi[\sigma]) * \rho = (\varphi * \rho)[\sigma]$. -/
theorem applyFormula_bindVar_of_inContext_zero {v v' d : ℕ} {φ : ModalFormula ℕ}
    {σ : ℕ → ModalFormula ℕ} (hφ : InContext v d φ)
    (hσ : ∀ k < v, InContext v' 0 (σ k)) (ρ : UniformReplacement) :
    ρ.applyFormula (φ.bindVar σ) = (ρ.applyFormula φ).bindVar σ := by
  rw [ρ.applyFormula_bindVar]
  refine ModalFormula.bindVar_congr fun k hk ↦ ?_
  exact (hσ k ((inContext_iff.mp hφ).1 k (UniformReplacement.mem_varList_applyFormula hk)))
    |>.applyFormula_eq_self_of_zero ρ

namespace ModalContextE

/-- Right action $x * \rho$ of a level-$1$ uniform replacement `ρ` on the Lindenbaum–Tarski modal
context Boolean algebra `ModalContextE v d`. -/
def applyUR {v d : ℕ} (x : ModalContextE v d) (ρ : UniformReplacement) : ModalContextE v d :=
  lift (fun φ ↦ ofFormula (ρ.applyFormula φ.1) (φ.2.applyFormula ρ))
    (fun _ _ h ↦ ofFormula_eq_iff.mpr (ρ.equiv_bot_applyFormula h)) x

lemma applyUR_def {v d : ℕ} (x : ModalContextE v d) (ρ : UniformReplacement) :
    x.applyUR ρ = lift (fun φ ↦ ofFormula (ρ.applyFormula φ.1) (φ.2.applyFormula ρ))
      (fun _ _ h ↦ ofFormula_eq_iff.mpr (ρ.equiv_bot_applyFormula h)) x := by rfl

@[simp, grind =] theorem applyUR_ofFormula {v d : ℕ} (φ : ModalFormula ℕ) (hφ : InContext v d φ)
    (ρ : UniformReplacement) :
    (ofFormula φ hφ).applyUR ρ = ofFormula (ρ.applyFormula φ) (hφ.applyFormula ρ) :=
  lift_ofFormula _ _ φ hφ

/-- Applying `ρ` to the canonical DCF representative formula `x.rep` is $\mathbf{E}$-equiprovable
to the canonical DCF representative `(x.applyUR ρ).rep`. -/
theorem equiv_rep_applyUR {v d : ℕ} (x : ModalContextE v d) (ρ : UniformReplacement) :
    (⊥ : ClassicalModalLogic ℕ).Equiv (ρ.applyFormula x.rep) (x.applyUR ρ).rep := by
  have heq := equiv_rep (x.rep_inContext.applyFormula ρ)
  rwa [← applyUR_ofFormula x.rep x.rep_inContext, ofFormula_rep] at heq

/-- Identity law for the right action of `UniformReplacement` on `ModalContextE v d`. -/
@[simp, grind =] theorem applyUR_one {v d : ℕ} (x : ModalContextE v d) : x.applyUR 1 = x := by
  induction x using ModalContextE.ind with | h φ _ =>
  rw [applyUR_ofFormula]
  exact ofFormula_eq_iff.mpr (UniformReplacement.equiv_bot_applyFormula_one φ)

/-- Associativity (right-monoid-action compatibility) of `ModalContextE.applyUR`:
$(x * \rho) * \rho' = x * (\rho \cdot \rho')$. -/
@[grind =] theorem applyUR_mul {v d : ℕ} (x : ModalContextE v d) (ρ ρ' : UniformReplacement) :
    (x.applyUR ρ).applyUR ρ' = x.applyUR (ρ * ρ') := by
  induction x using ModalContextE.ind with
  | h φ _ =>
    rw [applyUR_ofFormula, applyUR_ofFormula, applyUR_ofFormula]
    exact ofFormula_eq_iff.mpr (UniformReplacement.equiv_bot_applyFormula_mul ρ ρ' φ)

@[simp, grind =] theorem applyUR_top {v d : ℕ} (ρ : UniformReplacement) :
    (⊤ : ModalContextE v d).applyUR ρ = ⊤ := by
  rw [← ofFormula_top (inContext_top v d), applyUR_ofFormula, ofFormula_eq_iff, ρ.applyFormula_top]
  exact ClassicalModalLogic.Equiv.refl ⊥ _

@[simp, grind =] theorem applyUR_bot {v d : ℕ} (ρ : UniformReplacement) :
    (⊥ : ModalContextE v d).applyUR ρ = ⊥ := by
  rw [← ofFormula_bot (inContext_bot v d), applyUR_ofFormula, ofFormula_eq_iff, ρ.applyFormula_bot]
  exact ClassicalModalLogic.Equiv.refl ⊥ _

@[simp, grind =] theorem applyUR_sup {v d : ℕ} (x y : ModalContextE v d) (ρ : UniformReplacement) :
    (x ⊔ y).applyUR ρ = x.applyUR ρ ⊔ y.applyUR ρ := by
  induction x using ModalContextE.ind with | h φ hφ =>
  induction y using ModalContextE.ind with | h ψ hψ =>
  rw [← ofFormula_or φ ψ (hφ.or hψ), applyUR_ofFormula, applyUR_ofFormula, applyUR_ofFormula,
    ← ofFormula_or _ _ ((hφ.applyFormula ρ).or (hψ.applyFormula ρ)), ofFormula_eq_iff,
    ρ.applyFormula_or]
  exact ClassicalModalLogic.Equiv.refl ⊥ _

@[simp, grind =] theorem applyUR_inf {v d : ℕ} (x y : ModalContextE v d) (ρ : UniformReplacement) :
    (x ⊓ y).applyUR ρ = x.applyUR ρ ⊓ y.applyUR ρ := by
  induction x using ModalContextE.ind with | h φ hφ =>
  induction y using ModalContextE.ind with | h ψ hψ =>
  rw [← ofFormula_and φ ψ (hφ.and hψ), applyUR_ofFormula, applyUR_ofFormula, applyUR_ofFormula,
    ← ofFormula_and _ _ ((hφ.applyFormula ρ).and (hψ.applyFormula ρ)), ofFormula_eq_iff,
    ρ.applyFormula_and]
  exact ClassicalModalLogic.Equiv.refl ⊥ _

@[simp, grind =] theorem applyUR_compl {v d : ℕ} (x : ModalContextE v d) (ρ : UniformReplacement) :
    xᶜ.applyUR ρ = (x.applyUR ρ)ᶜ := by
  induction x using ModalContextE.ind with | h φ hφ =>
  rw [← ofFormula_neg φ hφ.neg, applyUR_ofFormula, applyUR_ofFormula,
    ← ofFormula_neg _ (hφ.applyFormula ρ).neg, ofFormula_eq_iff, ρ.applyFormula_neg]
  exact ClassicalModalLogic.Equiv.refl ⊥ _

/-- Every uniform replacement acts monotonically on `ModalContextE v d`. -/
theorem applyUR_le_of_le {v d : ℕ} {x y : ModalContextE v d} (h : x ≤ y)
    (ρ : UniformReplacement) : x.applyUR ρ ≤ y.applyUR ρ := by
  rw [← sup_eq_right] at h ⊢; rw [← applyUR_sup, h]

/-- Uniform replacement distributes over Boolean difference `\` in `ModalContextE v d`. -/
theorem applyUR_sdiff {v d : ℕ} (x y : ModalContextE v d) (ρ : UniformReplacement) :
    (x \ y).applyUR ρ = x.applyUR ρ \ y.applyUR ρ := by
  rw [sdiff_eq, sdiff_eq, applyUR_inf, applyUR_compl]

/-- Uniform replacement distributes over Heyting implication `⇨` in `ModalContextE v d`. -/
theorem applyUR_himp {v d : ℕ} (x y : ModalContextE v d) (ρ : UniformReplacement) :
    (x ⇨ y).applyUR ρ = x.applyUR ρ ⇨ y.applyUR ρ := by
  rw [himp_eq, himp_eq, applyUR_sup, applyUR_compl]

/-- Uniform replacement commutes with context promotion $\mathbf{E}[v, d] \to \mathbf{E}[v, d+1]$.
-/
@[simp, grind =] theorem applyUR_promote {v d : ℕ} (x : ModalContextE v d)
    (ρ : UniformReplacement) : x.promote.applyUR ρ = (x.applyUR ρ).promote := by
  induction x using ModalContextE.ind with | h φ hφ =>
  rw [promote_ofFormula, applyUR_ofFormula, applyUR_ofFormula, promote_ofFormula, ofFormula_eq_iff]
  exact ClassicalModalLogic.Equiv.refl ⊥ _

/-- Symmetric form of commutation between context promotion and `ModalContextE.applyUR`. -/
theorem promote_applyUR {v d : ℕ} (x : ModalContextE v d) (ρ : UniformReplacement) :
    (x.applyUR ρ).promote = x.promote.applyUR ρ := (applyUR_promote x ρ).symm

/-- At modal degree $0$, every uniform replacement acts as the identity on `ModalContextE v 0`. -/
theorem applyUR_zero_eq_self {v : ℕ} (x : ModalContextE v 0) (ρ : UniformReplacement) :
    x.applyUR ρ = x := by
  induction x using ModalContextE.ind with | h φ hφ =>
  rw [applyUR_ofFormula, ofFormula_eq_iff, hφ.applyFormula_eq_self_of_zero ρ]
  exact ClassicalModalLogic.Equiv.refl ⊥ φ

/-- Quotient-level commutation of `ModalContextE.applyUR` with any level-$0$ substitution
$\sigma : \mathbb{N} \to \mathcal{F}(v', 0)$ on variables $< v$. -/
theorem ofFormula_bindVar_applyUR {v v' d : ℕ} (φ : ModalFormula ℕ) (hφ : InContext v d φ)
    {σ : ℕ → ModalFormula ℕ} (hσ : ∀ k < v, InContext v' 0 (σ k)) (ρ : UniformReplacement) :
    (ofFormula (φ.bindVar σ) (hφ.bindVar hσ)).applyUR ρ =
      ofFormula ((ρ.applyFormula φ).bindVar σ) ((hφ.applyFormula ρ).bindVar hσ) := by
  rw [applyUR_ofFormula, ofFormula_eq_iff, applyFormula_bindVar_of_inContext_zero hφ hσ ρ]
  exact ClassicalModalLogic.Equiv.refl ⊥ _

end ModalContextE

namespace DCFMinterm

/-- Semantic preimage map on DCF minterms in context $(v, d)$ induced by a uniform replacement `ρ`,
evaluating the unique level-$d$ DCF minterm satisfied at the graded world $w_\nu$ in the
$\rho$-transformed graded neighborhood model $(\rho \cdot N_{v, d}, V_{v, d})$. -/
noncomputable def preimageUR {v d : ℕ} (ρ : UniformReplacement) (ν : DCFMinterm v d) :
    DCFMinterm v d :=
  evalMinterm d (ρ.transformNbhd (gradedNbhd v d)) (gradedVal v d) ⟨⟨d, Nat.lt_succ_self d⟩, ν⟩

lemma preimageUR_def {v d : ℕ} (ρ : UniformReplacement) (ν : DCFMinterm v d) :
    preimageUR ρ ν =
      evalMinterm d (ρ.transformNbhd (gradedNbhd v d)) (gradedVal v d)
        ⟨⟨d, Nat.lt_succ_self d⟩, ν⟩ := by rfl

end DCFMinterm

namespace ModalContextE

/-- Membership in the DCF minmatrix of $x * \rho$ is given by preimage membership under
`DCFMinterm.preimageUR ρ`: $\nu \in \mathrm{toFinset}(x * \rho) \iff \mathrm{preimageUR}(\rho, \nu)
\in \mathrm{toFinset}(x)$. -/
@[simp, grind =] theorem mem_toFinset_applyUR_iff {v d : ℕ} {x : ModalContextE v d}
    {ρ : UniformReplacement} {ν : DCFMinterm v d} :
    ν ∈ (x.applyUR ρ).toFinset ↔ DCFMinterm.preimageUR ρ ν ∈ x.toFinset := by
  induction x using ModalContextE.ind with
  | h φ hφ =>
    let wν : GradedWorld v d := ⟨⟨d, Nat.lt_succ_self d⟩, ν⟩
    have hlhs : ν ∈ dcfOf v d (ρ.applyFormula φ) ↔
        (ρ.applyFormula φ).SmSatisfies (gradedNbhd v d) (gradedVal v d) wν := by
      rw [← mem_dcfOf_evalMinterm (hφ.applyFormula ρ), evalMinterm_graded_eq le_rfl,
        gradedEvalAt_self]
    rw [applyUR_ofFormula, toFinset_ofFormula, toFinset_ofFormula, hlhs,
      UniformReplacement.smSatisfies_applyFormula_iff, ← mem_dcfOf_evalMinterm hφ,
      DCFMinterm.preimageUR_def]

/-- Explicit filter description of `(x.applyUR ρ).toFinset` via `DCFMinterm.preimageUR ρ`. -/
theorem toFinset_applyUR {v d : ℕ} (x : ModalContextE v d) (ρ : UniformReplacement) :
    (x.applyUR ρ).toFinset =
      Finset.univ.filter fun ν ↦ DCFMinterm.preimageUR ρ ν ∈ x.toFinset := by
  ext ν; simp

/-- Action of `ModalContextE.applyUR` on `ModalContextE.ofFinset` as preimage filtering under
`DCFMinterm.preimageUR`. -/
theorem ofFinset_applyUR {v d : ℕ} (Φ : Finset (DCFMinterm v d)) (ρ : UniformReplacement) :
    (ofFinset Φ).applyUR ρ =
      ofFinset (Finset.univ.filter fun ν ↦ DCFMinterm.preimageUR ρ ν ∈ Φ) := by
  ext ν; simp

/-- A DCF minterm $\nu$ belongs to the $\rho$-image of a singleton minterm $[\{\mu\}]$ if and only
if `DCFMinterm.preimageUR ρ ν = μ`. -/
@[grind =] theorem mem_toFinset_ofMinterm_applyUR_iff {v d : ℕ} {μ ν : DCFMinterm v d}
    {ρ : UniformReplacement} :
    ν ∈ ((ofMinterm μ).applyUR ρ).toFinset ↔ DCFMinterm.preimageUR ρ ν = μ := by simp

end ModalContextE

/-- Semantic DCF minterm evaluation in a $\rho$-transformed Scott–Montague neighborhood model
$(\rho \cdot N, V)$ factors through `DCFMinterm.preimageUR ρ`. -/
theorem evalMinterm_transformNbhd {v d : ℕ} {W : Type*} (ρ : UniformReplacement)
    (N : W → Set (Set W)) (V : ℕ → Set W) (w : W) :
    evalMinterm (v := v) d (ρ.transformNbhd N) V w =
      DCFMinterm.preimageUR ρ (evalMinterm d N V w) := by
  let μ := DCFMinterm.preimageUR ρ (evalMinterm (v := v) d N V w)
  rw [← smSatisfies_dcfMinterm_toFormula (μ := μ),
    ← UniformReplacement.smSatisfies_applyFormula_iff,
    ← mem_dcfOf_evalMinterm (μ.toFormula_inContext.applyFormula ρ),
    ← ModalContextE.toFinset_ofFormula _ (μ.toFormula_inContext.applyFormula ρ),
    ← ModalContextE.applyUR_ofFormula μ.toFormula μ.toFormula_inContext ρ,
    ← ModalContextE.ofMinterm_eq_ofFormula μ,
    ModalContextE.mem_toFinset_ofMinterm_applyUR_iff]

namespace DCFMinterm

/-- The unit uniform replacement `1` induces the identity preimage map on `DCFMinterm v d`. -/
@[simp, grind =] theorem preimageUR_one {v d : ℕ} (ν : DCFMinterm v d) :
    preimageUR (v := v) (d := d) 1 ν = ν := by
  rw [preimageUR_def, UniformReplacement.transformNbhd_one, evalMinterm_graded_eq le_rfl,
    gradedEvalAt_self]

/-- Contravariant (left-action) composition law for `DCFMinterm.preimageUR`:
`preimageUR (ρ * ρ') ν = preimageUR ρ (preimageUR ρ' ν)`. -/
@[grind =] theorem preimageUR_mul {v d : ℕ} (ρ ρ' : UniformReplacement) (ν : DCFMinterm v d) :
    preimageUR (ρ * ρ') ν = preimageUR ρ (preimageUR ρ' ν) := by
  let μ := preimageUR ρ (preimageUR ρ' ν)
  have hmem : ν ∈ (((ModalContextE.ofMinterm μ).applyUR ρ).applyUR ρ').toFinset := by simp [μ]
  rw [ModalContextE.applyUR_mul, ModalContextE.mem_toFinset_ofMinterm_applyUR_iff] at hmem
  exact hmem

/-- `DCFMinterm.preimageUR` preserves the propositional variable assignment of every DCF minterm. -/
@[simp, grind =] theorem vars_preimageUR {v d : ℕ} (ρ : UniformReplacement) (ν : DCFMinterm v d) :
    (preimageUR ρ ν).vars = ν.vars := by
  ext k; rw [Bool.eq_iff_iff, preimageUR_def, vars_evalMinterm_eq_true_iff, mem_gradedVal_fin]

/-- At modal degree $0$, `DCFMinterm.preimageUR ρ` fixes every DCF minterm. -/
theorem preimageUR_zero {v : ℕ} (ρ : UniformReplacement) (ν : DCFMinterm v 0) :
    preimageUR ρ ν = ν :=
  ext_zero fun k ↦ congr_fun (vars_preimageUR ρ ν) k

/-- Explicit modal factor formula for `DCFMinterm.preimageUR ρ` at modal degree $d + 1$ in terms of
the level-$d$ preimage filter `Ψ'`. -/
theorem modals_preimageUR {v d : ℕ} (ρ : UniformReplacement) (ν : DCFMinterm v (d + 1))
    (Ψ : Finset (DCFMinterm v d)) :
    (preimageUR ρ ν).modals Ψ =
      let Ψ' := Finset.univ.filter fun τ ↦ preimageUR ρ τ ∈ Ψ
      ρ.eta (decide (ν.parent ∈ Ψ')) (ν.modals Ψ') (ν.modals Ψ'ᶜ) := by
  let wν : GradedWorld v (d + 1) := ⟨⟨d + 1, Nat.lt_succ_self (d + 1)⟩, ν⟩
  let Ψ' : Finset (DCFMinterm v d) := Finset.univ.filter fun τ ↦ preimageUR ρ τ ∈ Ψ
  have hd : d ≤ d + 1 := Nat.le_succ d
  have hset : {u : GradedWorld v (d + 1) |
      evalMinterm d (ρ.transformNbhd (gradedNbhd v (d + 1))) (gradedVal v (d + 1)) u ∈ Ψ} =
      gradedMinmatrixSet hd Ψ' := by
    ext u; simp [Ψ', evalMinterm_transformNbhd, evalMinterm_graded_eq hd u]
  have hsetCompl : (gradedMinmatrixSet hd Ψ')ᶜᶜ = (gradedMinmatrixSet hd Ψ'ᶜ)ᶜ := by ext u; simp
  have ha : @decide (wν ∈ (gradedMinmatrixSet hd Ψ')ᶜᶜ) (Classical.dec _) =
      decide (ν.parent ∈ Ψ') :=
    @decide_eq_decide _ _ (Classical.dec _) _ |>.mpr (by
      rw [compl_compl, mem_gradedMinmatrixSet_iff, gradedEvalAt_of_le (w := wν) hd,
        ancestor_one_step])
  have hb : @decide ((gradedMinmatrixSet hd Ψ')ᶜ ∉ gradedNbhd v (d + 1) wν) (Classical.dec _) =
      ν.modals Ψ' :=
    Bool.eq_iff_iff.mpr (by
      rw [@decide_eq_true_iff _ (Classical.dec _), gradedNbhd_succ, Set.mem_ofPred_eq, not_not]
      simp)
  have hc : @decide ((gradedMinmatrixSet hd Ψ')ᶜᶜ ∉ gradedNbhd v (d + 1) wν) (Classical.dec _) =
      ν.modals Ψ'ᶜ :=
    Bool.eq_iff_iff.mpr (by
      rw [@decide_eq_true_iff _ (Classical.dec _), hsetCompl, gradedNbhd_succ, Set.mem_ofPred_eq,
        not_not]
      simp)
  exact Bool.eq_iff_iff.mpr (by
    rw [preimageUR_def, modals_evalMinterm_eq_true_iff, hset,
      UniformReplacement.mem_transformNbhd_iff, Bool.not_eq_false, ha, hb, hc])

/-- Recursive formula for `DCFMinterm.preimageUR ρ` on positive-degree minterms
`DCFMinterm v (d + 1)`. -/
theorem preimageUR_succ {v d : ℕ} (ρ : UniformReplacement) (ν : DCFMinterm v (d + 1)) :
    preimageUR ρ ν =
      mkSucc ν.vars (fun Ψ ↦
        let Ψ' := Finset.univ.filter fun τ ↦ preimageUR ρ τ ∈ Ψ
        ρ.eta (decide (ν.parent ∈ Ψ')) (ν.modals Ψ') (ν.modals Ψ'ᶜ)) :=
  ext_succ ((vars_preimageUR ρ ν).trans (vars_mkSucc _ _).symm)
    ((funext (modals_preimageUR ρ ν)).trans (modals_mkSucc _ _).symm)

/-- `DCFMinterm.preimageUR` commutes with immediate ancestry `DCFMinterm.parent`. -/
@[simp, grind =] theorem parent_preimageUR {v d : ℕ} (ρ : UniformReplacement)
    (ν : DCFMinterm v (d + 1)) :
    (preimageUR ρ ν).parent = preimageUR ρ ν.parent := by
  let μ := preimageUR ρ ν.parent
  have hmem : ν ∈ ((ModalContextE.ofMinterm μ).promote.applyUR ρ).toFinset := by
    rw [ModalContextE.applyUR_promote, ModalContextE.toFinset_promote, mem_dcfPromote,
      ModalContextE.mem_toFinset_ofMinterm_applyUR_iff]
  rwa [ModalContextE.mem_toFinset_applyUR_iff, ModalContextE.toFinset_promote, mem_dcfPromote,
    ModalContextE.toFinset_ofMinterm, Finset.mem_singleton] at hmem

/-- `DCFMinterm.preimageUR` commutes with iterated ancestry `DCFMinterm.ancestor` across any levels
$j \le i$. -/
theorem ancestor_preimageUR {v j i : ℕ} (h : j ≤ i) (ρ : UniformReplacement)
    (ν : DCFMinterm v i) :
    (preimageUR ρ ν).ancestor h = preimageUR ρ (ν.ancestor h) := by
  induction i with
  | zero => cases Nat.eq_zero_of_le_zero h; simp
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have h' : j ≤ i := Nat.le_of_lt_succ hlt
      rw [ancestor_succ h', parent_preimageUR, ih h', ancestor_succ h']

/-- Primary $(\mathrm{W}, \mathrm{D}, \mathrm{C}, \mathrm{V})$ state label of a positive-degree
DCF minterm $\mu \in \mathrm{DCFMinterm}(v, d + 1)$, recording its modal state pair
$(\mu.\mathrm{modals}(\top), \mu.\mathrm{modals}(\bot))$ for $(\Diamond\top, \Diamond\bot)$. -/
def primaryLabel {v d : ℕ} (μ : DCFMinterm v (d + 1)) : E01Atom :=
  E01Atom.equivBoolProd.symm (μ.modals Finset.univ, μ.modals ∅)

lemma primaryLabel_def {v d : ℕ} (μ : DCFMinterm v (d + 1)) :
    μ.primaryLabel = E01Atom.equivBoolProd.symm (μ.modals Finset.univ, μ.modals ∅) := by rfl

@[simp, grind =] theorem equivBoolProd_primaryLabel {v d : ℕ} (μ : DCFMinterm v (d + 1)) :
    E01Atom.equivBoolProd μ.primaryLabel = (μ.modals Finset.univ, μ.modals ∅) :=
  E01Atom.equivBoolProd.apply_symm_apply _

private lemma finset_dcfMinterm_zero_zero_eq_univ_or_empty (Ψ : Finset (DCFMinterm 0 0)) :
    Ψ = Finset.univ ∨ Ψ = ∅ := by
  have huniq : ∀ τ : DCFMinterm 0 0, τ = ofZero Fin.elim0 :=
    fun τ ↦ ext_zero fun k ↦ Fin.elim0 k
  by_cases hmem : ofZero Fin.elim0 ∈ Ψ
  · exact Or.inl (Finset.eq_univ_iff_forall.mpr fun τ ↦ huniq τ ▸ hmem)
  · exact Or.inr (Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ ↦ hmem (huniq τ ▸ hτ))

/-- Canonical bijection between the $4$ DCF minterms of context $(0, 1)$ and the four primary label
atoms $\{\mathrm{W}, \mathrm{D}, \mathrm{C}, \mathrm{V}\}$ (`E01Atom`). -/
def equivE01Atom : DCFMinterm 0 1 ≃ E01Atom where
  toFun := primaryLabel
  invFun A :=
    let p := E01Atom.equivBoolProd A
    mkSucc Fin.elim0 (fun Ψ ↦ if Ψ = Finset.univ then p.1 else p.2)
  left_inv μ := by
    refine ext_succ (ext_zero fun k ↦ Fin.elim0 k) (funext fun Ψ ↦ ?_)
    rcases finset_dcfMinterm_zero_zero_eq_univ_or_empty Ψ with rfl | rfl
    · simp [primaryLabel_def]
    · have hne : (∅ : Finset (DCFMinterm 0 0)) ≠ Finset.univ := fun hEq ↦
        Finset.notMem_empty default (hEq ▸ Finset.mem_univ default)
      simp [primaryLabel_def, hne]
  right_inv A := by
    have hne : (∅ : Finset (DCFMinterm 0 0)) ≠ Finset.univ := fun hEq ↦
      Finset.notMem_empty default (hEq ▸ Finset.mem_univ default)
    simp [primaryLabel_def, hne]

@[simp, grind =] theorem equivE01Atom_apply (μ : DCFMinterm 0 1) :
    equivE01Atom μ = μ.primaryLabel := by rfl
@[simp, grind =] theorem primaryLabel_equivE01Atom_symm (A : E01Atom) :
    (equivE01Atom.symm A).primaryLabel = A := equivE01Atom.apply_symm_apply A

private lemma decide_dia_top_bot_evalMinterm {v d : ℕ} {W : Type*} (N : W → Set (Set W))
    (V : ℕ → Set W) (w : W) :
    (@decide ((ModalFormula.top : ModalFormula ℕ).dia.SmSatisfies N V w) (Classical.dec _),
     @decide ((ModalFormula.bot : ModalFormula ℕ).dia.SmSatisfies N V w) (Classical.dec _)) =
      ((evalMinterm (v := v) (d + 1) N V w).modals Finset.univ,
       (evalMinterm (v := v) (d + 1) N V w).modals ∅) := by
  have htop : @decide ((ModalFormula.top : ModalFormula ℕ).dia.SmSatisfies N V w)
      (Classical.dec _) = (evalMinterm (v := v) (d + 1) N V w).modals Finset.univ :=
    Bool.eq_iff_iff.mpr (by simp [modals_evalMinterm_eq_true_iff])
  have hbot : @decide ((ModalFormula.bot : ModalFormula ℕ).dia.SmSatisfies N V w)
      (Classical.dec _) = (evalMinterm (v := v) (d + 1) N V w).modals ∅ :=
    Bool.eq_iff_iff.mpr (by simp [modals_evalMinterm_eq_true_iff])
  exact Prod.ext htop hbot

/-- Equivariance of `DCFMinterm.primaryLabel` under `DCFMinterm.preimageUR`: the primary label of
`preimageUR ρ ν` equals `UniformReplacement.toE01End ρ ν.primaryLabel`. -/
@[simp, grind =] theorem primaryLabel_preimageUR {v d : ℕ} (ρ : UniformReplacement)
    (ν : DCFMinterm v (d + 1)) :
    (preimageUR ρ ν).primaryLabel = UniformReplacement.toE01End ρ ν.primaryLabel := by
  let wν : GradedWorld v (d + 1) := ⟨⟨d + 1, Nat.lt_succ_self (d + 1)⟩, ν⟩
  let A := (preimageUR ρ ν).primaryLabel
  have hsat : (ρ.applyFormula (A.toFormula : ModalFormula ℕ)).SmSatisfies
      (gradedNbhd v (d + 1)) (gradedVal v (d + 1)) wν := by
    rw [UniformReplacement.smSatisfies_applyFormula_iff, E01Atom.smSatisfies_toFormula,
      decide_dia_top_bot_evalMinterm (v := v) (d := d), ← preimageUR_def]
    exact (equivBoolProd_primaryLabel (preimageUR ρ ν)).symm
  rw [E01Atom.smSatisfies_applyFormula_toFormula,
    decide_dia_top_bot_evalMinterm (v := v) (d := d), evalMinterm_graded_eq le_rfl,
    gradedEvalAt_self, ← primaryLabel_def] at hsat
  exact hsat.symm

/-- On `DCFMinterm 0 1`, `DCFMinterm.preimageUR ρ` transports `DCFMinterm.equivE01Atom.symm` via
`UniformReplacement.toE01End ρ`. -/
@[simp, grind =] theorem preimageUR_equivE01Atom {ρ : UniformReplacement} (A : E01Atom) :
    preimageUR ρ (equivE01Atom.symm A) = equivE01Atom.symm (UniformReplacement.toE01End ρ A) := by
  apply equivE01Atom.injective; simp

end DCFMinterm

namespace ModalContextE

/-- Distinct DCF minterms map to disjoint elements of `ModalContextE v d` under any uniform
replacement `ρ`. -/
theorem ofMinterm_applyUR_inf_eq_bot_of_ne {v d : ℕ} {μ₁ μ₂ : DCFMinterm v d} (hne : μ₁ ≠ μ₂)
    (ρ : UniformReplacement) :
    (ofMinterm μ₁).applyUR ρ ⊓ (ofMinterm μ₂).applyUR ρ = ⊥ := by
  ext ν
  simp only [toFinset_inf, Finset.mem_inter, mem_toFinset_applyUR_iff, toFinset_ofMinterm,
    Finset.mem_singleton, toFinset_bot, Finset.notMem_empty, iff_false, not_and]
  rintro rfl; exact hne

/-- `Disjoint` formulation of pairwise orthogonality of `(ofMinterm μ).applyUR ρ` for distinct
minterms $\mu_1 \ne \mu_2$. -/
theorem disjoint_ofMinterm_applyUR_of_ne {v d : ℕ} {μ₁ μ₂ : DCFMinterm v d} (hne : μ₁ ≠ μ₂)
    (ρ : UniformReplacement) :
    Disjoint ((ofMinterm μ₁).applyUR ρ) ((ofMinterm μ₂).applyUR ρ) :=
  disjoint_iff.mpr (ofMinterm_applyUR_inf_eq_bot_of_ne hne ρ)

/-- Under any uniform replacement `ρ`, the `ρ`-images of all DCF minterms in context $(v, d)$ span
$\top \in \mathbf{E}[v, d]$ (and hence form a Boolean partition of unity up to possibly empty
blocks). -/
theorem sup_univ_ofMinterm_applyUR {v d : ℕ} (ρ : UniformReplacement) :
    (Finset.univ : Finset (DCFMinterm v d)).sup (fun μ ↦ (ofMinterm μ).applyUR ρ) = ⊤ := by
  rw [eq_top_iff, le_iff_toFinset_subset]; intro ν _
  exact (le_iff_toFinset_subset.mp
    (Finset.le_sup (f := fun μ ↦ (ofMinterm μ).applyUR ρ)
      (Finset.mem_univ (DCFMinterm.preimageUR ρ ν))))
    (mem_toFinset_ofMinterm_applyUR_iff.mpr rfl)

/-- Every transformed context class `x.applyUR ρ` decomposes as the supremum of
`(ofMinterm μ).applyUR ρ` over $\mu \in x.\mathrm{toFinset}$. -/
theorem applyUR_eq_sup_ofMinterm_applyUR {v d : ℕ} (x : ModalContextE v d)
    (ρ : UniformReplacement) :
    x.applyUR ρ = x.toFinset.sup (fun μ ↦ (ofMinterm μ).applyUR ρ) := by
  refine le_antisymm ?_ (Finset.sup_le fun μ hμ ↦
    applyUR_le_of_le (le_iff_toFinset_subset.mpr (by rw [toFinset_ofMinterm]; simpa using hμ)) ρ)
  rw [le_iff_toFinset_subset]; intro ν hν
  exact (le_iff_toFinset_subset.mp
    (Finset.le_sup (f := fun μ ↦ (ofMinterm μ).applyUR ρ)
      (mem_toFinset_applyUR_iff.mp hν)))
    (mem_toFinset_ofMinterm_applyUR_iff.mpr rfl)

/-- Sharpness witness for non-prime uniform replacements: under the non-invertible constant-`false`
uniform replacement $\rho_{\bot}(e) = \bot$, one minterm of $\mathbf{E}[0, 1]$ collapses to $\bot$
while another expands to $\top$, so non-prime uniform replacements do not map single minterms to
single minterms. -/
theorem exists_nonPrime_ofMinterm_applyUR_eq_bot_and_top :
    ∃ ρ : UniformReplacement, ¬ IsUnit ρ ∧
      ∃ μ₁ μ₂ : DCFMinterm 0 1,
        (ofMinterm μ₁).applyUR ρ = ⊥ ∧ (ofMinterm μ₂).applyUR ρ = ⊤ := by
  let ρ : UniformReplacement := ⟨fun _ _ _ ↦ false⟩
  have hnotUnit : ¬ IsUnit ρ := by
    rintro ⟨u, hu⟩
    have h₁ : (u.val * u⁻¹.val).eta true true true = true := by
      rw [Units.mul_inv]; exact UniformReplacement.eta_one true true true
    rw [hu, UniformReplacement.eta_mul] at h₁; exact Bool.noConfusion h₁
  let μ₁ : DCFMinterm 0 1 := DCFMinterm.mkSucc Fin.elim0 (fun _ ↦ true)
  let μ₂ : DCFMinterm 0 1 := DCFMinterm.mkSucc Fin.elim0 (fun _ ↦ false)
  have hpre : ∀ ν : DCFMinterm 0 1, DCFMinterm.preimageUR ρ ν = μ₂ := fun ν ↦ by
    rw [DCFMinterm.preimageUR_succ]
    exact congr_arg₂ DCFMinterm.mkSucc (Subsingleton.elim _ _) rfl
  refine ⟨ρ, hnotUnit, μ₁, μ₂, ?_, ?_⟩
  · ext ν
    simp only [mem_toFinset_ofMinterm_applyUR_iff, hpre ν, toFinset_bot, Finset.notMem_empty,
      iff_false]
    intro hEq
    have hm := congr_fun (congr_arg DCFMinterm.modals hEq) ∅
    rw [DCFMinterm.modals_mkSucc, DCFMinterm.modals_mkSucc] at hm
    exact Bool.noConfusion hm
  · ext ν; simp [hpre ν]

end ModalContextE
end ContextActionAndMintermPreimage

/-! ### Prime Uniform Replacement Minterm Permutations and Context Automorphisms -/

section PrimeURMintermBijectionAndContextAutomorphisms

namespace DCFMinterm

/-- Bijection (permutation) $f_\varrho : \mathrm{DCFMinterm}(v, d) \simeq
\mathrm{DCFMinterm}(v, d)$ induced on the DCF minterms of context $(v, d)$ by a prime uniform
replacement $\varrho \in \mathcal{R}_p(1)$, sending $\mu \mapsto \mu * \varrho$. -/
noncomputable def primeUREquiv (v d : ℕ) (ϱ : PrimeUR) : Equiv.Perm (DCFMinterm v d) where
  toFun := preimageUR ϱ⁻¹.val
  invFun := preimageUR ϱ.val
  left_inv ν := by rw [← preimageUR_mul, Units.mul_inv, preimageUR_one]
  right_inv ν := by rw [← preimageUR_mul, Units.inv_mul, preimageUR_one]

theorem primeUREquiv_apply (v d : ℕ) (ϱ : PrimeUR) (μ : DCFMinterm v d) :
    primeUREquiv v d ϱ μ = preimageUR ϱ⁻¹.val μ := by rfl
@[simp, grind =] theorem primeUREquiv_symm_apply (v d : ℕ) (ϱ : PrimeUR) (μ : DCFMinterm v d) :
    (primeUREquiv v d ϱ).symm μ = preimageUR ϱ.val μ := by rfl

/-- The inverse of the minterm permutation `DCFMinterm.primeUREquiv v d ϱ` is
`DCFMinterm.primeUREquiv v d ϱ⁻¹`. -/
theorem primeUREquiv_symm (v d : ℕ) (ϱ : PrimeUR) :
    (primeUREquiv v d ϱ).symm = primeUREquiv v d ϱ⁻¹ := by ext μ; simp [primeUREquiv_apply]

/-- The identity prime uniform replacement `1` induces the identity permutation on
`DCFMinterm v d`. -/
@[simp] theorem primeUREquiv_one (v d : ℕ) : primeUREquiv v d 1 = 1 := by
  ext μ; simp [primeUREquiv_apply]

/-- Right-action composition law for `DCFMinterm.primeUREquiv`:
`primeUREquiv v d (ϱ₁ * ϱ₂) μ = primeUREquiv v d ϱ₂ (primeUREquiv v d ϱ₁ μ)`. -/
theorem primeUREquiv_mul (v d : ℕ) (ϱ₁ ϱ₂ : PrimeUR) (μ : DCFMinterm v d) :
    primeUREquiv v d (ϱ₁ * ϱ₂) μ = primeUREquiv v d ϱ₂ (primeUREquiv v d ϱ₁ μ) := by
  rw [primeUREquiv_apply, mul_inv_rev, Units.val_mul, preimageUR_mul, ← primeUREquiv_apply,
    ← primeUREquiv_apply]

/-- At modal degree $0$, every prime uniform replacement acts trivially on `DCFMinterm v 0`. -/
theorem primeUREquiv_zero (v : ℕ) (ϱ : PrimeUR) : primeUREquiv v 0 ϱ = 1 := by
  ext μ; exact preimageUR_zero ϱ⁻¹.val μ

@[simp, grind =] theorem vars_primeUREquiv (v d : ℕ) (ϱ : PrimeUR) (μ : DCFMinterm v d) :
    (primeUREquiv v d ϱ μ).vars = μ.vars := vars_preimageUR ϱ⁻¹.val μ

@[simp, grind =] theorem parent_primeUREquiv (v d : ℕ) (ϱ : PrimeUR)
    (μ : DCFMinterm v (d + 1)) :
    (primeUREquiv v (d + 1) ϱ μ).parent = primeUREquiv v d ϱ μ.parent :=
  parent_preimageUR ϱ⁻¹.val μ

/-- `DCFMinterm.primeUREquiv` commutes with iterated ancestry `DCFMinterm.ancestor` across any
levels $j \le i$. -/
theorem ancestor_primeUREquiv {v j i : ℕ} (h : j ≤ i) (ϱ : PrimeUR) (μ : DCFMinterm v i) :
    (primeUREquiv v i ϱ μ).ancestor h = primeUREquiv v j ϱ (μ.ancestor h) :=
  ancestor_preimageUR h ϱ⁻¹.val μ

/-- Prime uniform replacements permute the primary $(\mathrm{W}, \mathrm{D}, \mathrm{C},
\mathrm{V})$ labels of positive-degree DCF minterms via `(PrimeUR.mulEquivPermE01Atom ϱ)⁻¹`. -/
@[simp, grind =] theorem primaryLabel_primeUREquiv (v d : ℕ) (ϱ : PrimeUR)
    (μ : DCFMinterm v (d + 1)) :
    (primeUREquiv v (d + 1) ϱ μ).primaryLabel =
      (PrimeUR.mulEquivPermE01Atom ϱ)⁻¹ μ.primaryLabel := by
  rw [primeUREquiv_apply, primaryLabel_preimageUR, ← PrimeUR.mulEquivPermE01Atom_apply, map_inv]

/-- Every primary label $A \in \{\mathrm{W}, \mathrm{D}, \mathrm{C}, \mathrm{V}\}$ is realized by a
DCF minterm in every positive-degree context $(v, d + 1)$. -/
theorem primaryLabel_surjective (v d : ℕ) : Function.Surjective (@primaryLabel v d) := by
  intro A
  let p := E01Atom.equivBoolProd A
  have hne : (∅ : Finset (DCFMinterm v d)) ≠ Finset.univ := fun hEq ↦
    Finset.notMem_empty default (hEq ▸ Finset.mem_univ default)
  refine ⟨mkSucc (fun _ ↦ false)
    (fun Ψ ↦ if Ψ = Finset.univ then p.1 else if Ψ = ∅ then p.2 else false), ?_⟩
  rw [primaryLabel_def]; simp only [modals_mkSucc, ↓reduceIte, hne]
  exact E01Atom.equivBoolProd.symm_apply_apply A

/-- Faithfulness of the prime uniform replacement permutation action on DCF minterms in every
positive-degree context $(v, d + 1)$: distinct $\varrho_1, \varrho_2 \in \mathcal{R}_p(1)$ induce
distinct permutations of `DCFMinterm v (d + 1)`. -/
theorem primeUREquiv_succ_injective (v d : ℕ) : Function.Injective (primeUREquiv v (d + 1)) := by
  intro ϱ₁ ϱ₂ hEq
  refine PrimeUR.mulEquivPermE01Atom.injective (inv_injective (Equiv.ext fun A ↦ ?_))
  obtain ⟨μ, rfl⟩ := primaryLabel_surjective v d A
  have hμ := congr_arg primaryLabel (Equiv.congr_fun hEq μ)
  rwa [primaryLabel_primeUREquiv, primaryLabel_primeUREquiv] at hμ

end DCFMinterm

namespace ModalContextE

/-- Every prime uniform replacement maps each singleton DCF minterm $[\{\mu\}] \in \mathbf{E}[v, d]$
to the single DCF minterm $[\{f_\varrho(\mu)\}]$. -/
@[simp, grind =] theorem ofMinterm_applyUR_primeUR {v d : ℕ} (μ : DCFMinterm v d) (ϱ : PrimeUR) :
    (ofMinterm μ).applyUR ϱ.val = ofMinterm (DCFMinterm.primeUREquiv v d ϱ μ) := by
  ext ν
  rw [mem_toFinset_ofMinterm_applyUR_iff, toFinset_ofMinterm, Finset.mem_singleton,
    ← DCFMinterm.primeUREquiv_symm_apply v d ϱ ν, Equiv.symm_apply_eq]

/-- Syntactic equiprovability in $\mathbf{E}$ between `ϱ.val.applyFormula μ.toFormula` and
`(DCFMinterm.primeUREquiv v d ϱ μ).toFormula`. -/
theorem equiv_bot_toFormula_applyFormula_primeUR {v d : ℕ} (μ : DCFMinterm v d) (ϱ : PrimeUR) :
    (⊥ : ClassicalModalLogic ℕ).Equiv (ϱ.val.applyFormula μ.toFormula)
      (DCFMinterm.primeUREquiv v d ϱ μ).toFormula := by
  have hEq : ofFormula (ϱ.val.applyFormula μ.toFormula)
      (μ.toFormula_inContext.applyFormula ϱ.val) =
      ofFormula (DCFMinterm.primeUREquiv v d ϱ μ).toFormula
        (DCFMinterm.primeUREquiv v d ϱ μ).toFormula_inContext := by
    rw [← applyUR_ofFormula μ.toFormula μ.toFormula_inContext, ← ofMinterm_eq_ofFormula,
      ← ofMinterm_eq_ofFormula, ofMinterm_applyUR_primeUR]
  exact ofFormula_eq_iff.mp hEq

/-- Under a prime uniform replacement `ϱ`, the DCF minterm set of `x.applyUR ϱ.val` is the image
of `x.toFinset` under `DCFMinterm.primeUREquiv v d ϱ`. -/
theorem toFinset_applyUR_primeUR {v d : ℕ} (x : ModalContextE v d) (ϱ : PrimeUR) :
    (x.applyUR ϱ.val).toFinset = x.toFinset.image (DCFMinterm.primeUREquiv v d ϱ) := by
  ext ν
  rw [mem_toFinset_applyUR_iff, Finset.mem_image, ← DCFMinterm.primeUREquiv_symm_apply v d ϱ ν]
  refine ⟨fun h ↦ ⟨(DCFMinterm.primeUREquiv v d ϱ).symm ν, h,
    (DCFMinterm.primeUREquiv v d ϱ).apply_symm_apply ν⟩, ?_⟩
  rintro ⟨μ, hμ, rfl⟩; rwa [(DCFMinterm.primeUREquiv v d ϱ).symm_apply_apply μ]

/-- Action of a prime uniform replacement `ϱ` on `ModalContextE.ofFinset` transports the minmatrix
via `Finset.image (DCFMinterm.primeUREquiv v d ϱ)`. -/
theorem ofFinset_applyUR_primeUR {v d : ℕ} (Φ : Finset (DCFMinterm v d)) (ϱ : PrimeUR) :
    (ofFinset Φ).applyUR ϱ.val = ofFinset (Φ.image (DCFMinterm.primeUREquiv v d ϱ)) := by
  ext ν; rw [toFinset_applyUR_primeUR, toFinset_ofFinset, toFinset_ofFinset]

/-- Prime uniform replacements preserve the number of DCF minterms of every context element
$x \in \mathbf{E}[v, d]$. -/
@[simp] theorem card_toFinset_applyUR_primeUR {v d : ℕ} (x : ModalContextE v d) (ϱ : PrimeUR) :
    (x.applyUR ϱ.val).toFinset.card = x.toFinset.card := by
  rw [toFinset_applyUR_primeUR,
    Finset.card_image_of_injective _ (DCFMinterm.primeUREquiv v d ϱ).injective]

/-- Order (hence Boolean lattice) automorphism $f_\varrho : \mathbf{E}[v, d] \simeq_o
\mathbf{E}[v, d]$ induced by a prime uniform replacement $\varrho \in \mathcal{R}_p(1)$, sending
$x \mapsto x * \varrho$. -/
def primeUROrderIso (v d : ℕ) (ϱ : PrimeUR) : ModalContextE v d ≃o ModalContextE v d where
  toFun x := x.applyUR ϱ.val
  invFun x := x.applyUR ϱ⁻¹.val
  left_inv x := by dsimp only; rw [applyUR_mul, Units.mul_inv, applyUR_one]
  right_inv x := by dsimp only; rw [applyUR_mul, Units.inv_mul, applyUR_one]
  map_rel_iff' := by
    intro x y; change x.applyUR ϱ.val ≤ y.applyUR ϱ.val ↔ x ≤ y
    refine ⟨fun h ↦ ?_, fun h ↦ applyUR_le_of_le h ϱ.val⟩
    simpa only [applyUR_mul, Units.mul_inv, applyUR_one] using applyUR_le_of_le h ϱ⁻¹.val

@[simp, grind =] theorem primeUROrderIso_apply (v d : ℕ) (ϱ : PrimeUR) (x : ModalContextE v d) :
    primeUROrderIso v d ϱ x = x.applyUR ϱ.val := by rfl
@[simp, grind =] theorem primeUROrderIso_symm_apply (v d : ℕ) (ϱ : PrimeUR)
    (x : ModalContextE v d) :
    (primeUROrderIso v d ϱ).symm x = x.applyUR ϱ⁻¹.val := by rfl

/-- The inverse of `ModalContextE.primeUROrderIso v d ϱ` is
`ModalContextE.primeUROrderIso v d ϱ⁻¹`. -/
theorem primeUROrderIso_symm (v d : ℕ) (ϱ : PrimeUR) :
    (primeUROrderIso v d ϱ).symm = primeUROrderIso v d ϱ⁻¹ :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- The unit prime uniform replacement `1` induces the identity order automorphism of
`ModalContextE v d`. -/
@[simp] theorem primeUROrderIso_one (v d : ℕ) :
    primeUROrderIso v d 1 = OrderIso.refl (ModalContextE v d) :=
  DFunLike.ext _ _ fun x ↦ applyUR_one x

/-- Right-action composition law for `ModalContextE.primeUROrderIso`:
`primeUROrderIso v d (ϱ₁ * ϱ₂) = (primeUROrderIso v d ϱ₁).trans (primeUROrderIso v d ϱ₂)`. -/
theorem primeUROrderIso_mul (v d : ℕ) (ϱ₁ ϱ₂ : PrimeUR) :
    primeUROrderIso v d (ϱ₁ * ϱ₂) =
      (primeUROrderIso v d ϱ₁).trans (primeUROrderIso v d ϱ₂) :=
  DFunLike.ext _ _ fun x ↦ (applyUR_mul x ϱ₁.val ϱ₂.val).symm

/-- Faithfulness of `ModalContextE.primeUROrderIso` in every positive-degree context $(v, d + 1)$:
distinct prime uniform replacements induce distinct lattice automorphisms of $\mathbf{E}[v, d + 1]$.
-/
theorem primeUROrderIso_succ_injective (v d : ℕ) :
    Function.Injective (primeUROrderIso v (d + 1)) := by
  intro ϱ₁ ϱ₂ hEq
  refine DCFMinterm.primeUREquiv_succ_injective v d (Equiv.ext fun μ ↦ ?_)
  have hμ := congr_arg toFinset (DFunLike.congr_fun hEq (ofMinterm μ))
  simpa only [primeUROrderIso_apply, ofMinterm_applyUR_primeUR, toFinset_ofMinterm,
    Finset.singleton_inj] using hμ

end ModalContextE
end PrimeURMintermBijectionAndContextAutomorphisms

end Papers.arxiv_2103_12709

end
