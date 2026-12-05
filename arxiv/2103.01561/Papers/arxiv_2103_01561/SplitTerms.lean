module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "Ideals in BIT speciale
   varieties", arXiv:2103.01561, https://arxiv.org/abs/2103.01561. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01561.Defs

/-!
# Syntactic Split-Term Constructors and Candidate Ideal-Determining Sets

Syntactic `FirstOrder.Language.SplitTerm` constructors for equations `(2.14)`–`(2.21)` and the
candidate ideal-determining term sets of Theorem 2.6 in Dali Zangurashvili, *Ideals in BIT
speciale varieties* (`arXiv:2103.01561`), formalized under standard Lean axioms:

- Atomic and coset split terms: `zeroSplitTerm`, `thetaIdealSplitTerm`, `alphaIdealSplitTerm`,
  `alphaZeroSplitTerm`, `alphaDiagThetaSplitTerm`, `alphaTermMultiThetaSplitTerm`,
  `alphaFunMultiThetaSplitTerm`, `alphaThetaMultiThetaSplitTerm`, `alphaAlphaMultiThetaSplitTerm`,
  `alphaTermSingleThetaSplitTerm`, `alphaFunSingleThetaSplitTerm`, `funIdealSplitTerm`, and
  `subalgebraSplitTerms`.
- Candidate ideal-term sets `idealTermSetI`–`idealTermSetIV` and semi-abelian counterparts
  `semiAbelianTermSetI`–`semiAbelianTermSetIV`, together with `Variety.IsIdealTerm` membership
  theorems and `SplitTerm.ClosedSet` characterizations matching `Thm25CondII`–`Thm25CondV` and
  `Thm25SemiAbelianCondII`–`Thm25SemiAbelianCondV`.

## Main declarations

- `Papers.«arxiv-2103.01561».zeroSplitTerm`, `Papers.«arxiv-2103.01561».thetaIdealSplitTerm`,
  `Papers.«arxiv-2103.01561».alphaIdealSplitTerm`, `Papers.«arxiv-2103.01561».alphaZeroSplitTerm`,
  `Papers.«arxiv-2103.01561».alphaDiagThetaSplitTerm`.
- `Papers.«arxiv-2103.01561».alphaTermMultiThetaSplitTerm`,
  `Papers.«arxiv-2103.01561».alphaFunMultiThetaSplitTerm`,
  `Papers.«arxiv-2103.01561».alphaThetaMultiThetaSplitTerm`,
  `Papers.«arxiv-2103.01561».alphaAlphaMultiThetaSplitTerm`.
- `Papers.«arxiv-2103.01561».alphaTermSingleThetaSplitTerm`,
  `Papers.«arxiv-2103.01561».alphaFunSingleThetaSplitTerm`,
  `Papers.«arxiv-2103.01561».funIdealSplitTerm`, `Papers.«arxiv-2103.01561».subalgebraSplitTerms`.
- `Papers.«arxiv-2103.01561».idealTermSetI`–`Papers.«arxiv-2103.01561».idealTermSetIV`,
  `Papers.«arxiv-2103.01561».semiAbelianTermSetI`–`Papers.«arxiv-2103.01561».semiAbelianTermSetIV`.

## Source correspondence

- `main.tex` (`arXiv:2103.01561`), Section 2, Theorem 2.6 and
  equations `(2.14)`–`(2.21)` (lines 338–393).
-/

public section

universe u v w

namespace Papers.arxiv_2103_01561

open FirstOrder FirstOrder.Language

section SplitTermConstructors
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private theorem realize_zeroRelabel (ut : L.UrsiniTerms) {α : Type*} (v : α → M) :
    (ut.zero.relabel Empty.elim : L.Term α).realize v = ut.evalZero M := by
  rw [Term.realize_relabel, ut.evalZero_def, closedEval_def]
  congr 1; funext e; exact e.elim

private theorem realize_alphaSubst (ut : L.UrsiniTerms) {α : Type*} (i : Fin ut.arity)
    (t₁ t₂ : L.Term α) (v : α → M) :
    ((ut.alpha i).subst ![t₁, t₂]).realize v = ut.evalAlpha i (t₁.realize v) (t₂.realize v) := by
  rw [Term.realize_subst, ut.evalAlpha_def]
  congr 1; funext j; fin_cases j <;> rfl

private theorem realize_thetaSubst (ut : L.UrsiniTerms) {α : Type*}
    (ts : Fin ut.arity → L.Term α) (t₀ : L.Term α) (v : α → M) :
    (ut.theta.subst (Fin.snoc ts t₀)).realize v =
      ut.evalTheta (fun i ↦ (ts i).realize v) (t₀.realize v) := by
  rw [Term.realize_subst, ut.evalTheta_def]
  congr 1; funext j; refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp

private theorem mk_isIdealTerm {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) (t : L.SplitTerm)
    (ht : ∀ (A : Type u) [L.Structure A], ut.HoldsIn A →
      ∀ x : Fin t.paramArity → A, t.eval x (fun _ ↦ ut.evalZero A) = ut.evalZero A) :
    V.IsIdealTerm ut.zero t :=
  (Variety.isIdealTerm_iff V ut.zero t).mpr fun A _ hA ↦
    (SplitTerm.isIdealTermIn_iff t ut.zero A).mpr (ht A (hut.holdsIn hA))

/-- Split term representing the closed constant `0`. -/
@[expose] def zeroSplitTerm (ut : L.UrsiniTerms) : L.SplitTerm :=
  ⟨0, 0, ut.zero.relabel Empty.elim⟩
theorem zeroSplitTerm_def (ut : L.UrsiniTerms) :
    zeroSplitTerm ut = ⟨0, 0, ut.zero.relabel Empty.elim⟩ := rfl
@[simp, grind =] theorem zeroSplitTerm_paramArity (ut : L.UrsiniTerms) :
    (zeroSplitTerm ut).paramArity = 0 := rfl
@[simp, grind =] theorem zeroSplitTerm_idealArity (ut : L.UrsiniTerms) :
    (zeroSplitTerm ut).idealArity = 0 := rfl
@[simp, grind =] theorem eval_zeroSplitTerm (ut : L.UrsiniTerms) (x y : Fin 0 → M) :
    (zeroSplitTerm ut).eval x y = ut.evalZero M :=
  (SplitTerm.eval_def (zeroSplitTerm ut) x y).trans (realize_zeroRelabel ut _)
theorem isIdealTerm_zeroSplitTerm (V : L.Variety) (ut : L.UrsiniTerms) :
    V.IsIdealTerm ut.zero (zeroSplitTerm ut) :=
  (Variety.isIdealTerm_iff V ut.zero _).mpr fun A _ _ ↦
    (SplitTerm.isIdealTermIn_iff _ ut.zero A).mpr fun x ↦ eval_zeroSplitTerm ut x _
@[simp, grind =] theorem closedSet_zeroSplitTerm_iff (ut : L.UrsiniTerms) (H : Set M) :
    (zeroSplitTerm ut).ClosedSet H ↔ ut.evalZero M ∈ H := by
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun h ↦ ?_, fun h x y _ ↦ (eval_zeroSplitTerm ut x y).symm ▸ h⟩
  have h0 := h Fin.elim0 Fin.elim0 fun j : Fin 0 ↦ j.elim0
  rwa [eval_zeroSplitTerm] at h0

/-- Pure-ideal split term `θ(y₁, …, yₙ, yₙ₊₁)`. -/
@[expose] def thetaIdealSplitTerm (ut : L.UrsiniTerms) : L.SplitTerm :=
  ⟨0, ut.arity + 1, ut.theta.relabel Sum.inr⟩
theorem thetaIdealSplitTerm_def (ut : L.UrsiniTerms) :
    thetaIdealSplitTerm ut = ⟨0, ut.arity + 1, ut.theta.relabel Sum.inr⟩ := rfl
@[simp, grind =] theorem thetaIdealSplitTerm_paramArity (ut : L.UrsiniTerms) :
    (thetaIdealSplitTerm ut).paramArity = 0 := rfl
@[simp, grind =] theorem thetaIdealSplitTerm_idealArity (ut : L.UrsiniTerms) :
    (thetaIdealSplitTerm ut).idealArity = ut.arity + 1 := rfl
@[simp, grind =] theorem eval_thetaIdealSplitTerm (ut : L.UrsiniTerms) (x : Fin 0 → M)
    (y : Fin (ut.arity + 1) → M) :
    (thetaIdealSplitTerm ut).eval x y = ut.evalTheta (Fin.init y) (y (Fin.last ut.arity)) := by
  rw [SplitTerm.eval_def (thetaIdealSplitTerm ut) x y]
  change (ut.theta.relabel Sum.inr).realize (Sum.elim x y) = _
  rw [Term.realize_relabel, ut.evalTheta_def]
  congr 1; exact (Fin.snoc_init_self y).symm
theorem isIdealTerm_thetaIdealSplitTerm {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) : V.IsIdealTerm ut.zero (thetaIdealSplitTerm ut) :=
  mk_isIdealTerm hut _ fun _ _ hA x ↦
    (eval_thetaIdealSplitTerm ut x _).trans (hA.theta_zero _)
@[simp, grind =] theorem closedSet_thetaIdealSplitTerm_iff (ut : L.UrsiniTerms) (H : Set M) :
    (thetaIdealSplitTerm ut).ClosedSet H ↔ ClosedUnderTheta ut H := by
  rw [SplitTerm.closedSet_iff, closedUnderTheta_iff]
  refine ⟨fun hc h y₀ hh hy₀ ↦ ?_, fun hθ x y hy ↦ (eval_thetaIdealSplitTerm ut x y).symm ▸
    hθ (Fin.init y) (y (Fin.last ut.arity)) (fun r ↦ hy r.castSucc) (hy (Fin.last ut.arity))⟩
  let y : Fin (ut.arity + 1) → M := Fin.snoc (α := fun _ ↦ M) h y₀
  have h0 := hc Fin.elim0 y
    (Fin.lastCases (by simpa [y] using hy₀) (fun r ↦ by simpa [y] using hh r))
  rw [eval_thetaIdealSplitTerm ut Fin.elim0 y] at h0
  simpa [y] using h0

/-- Pure-ideal split term `αᵢ(y₁, y₂)`. -/
@[expose] def alphaIdealSplitTerm (ut : L.UrsiniTerms) (i : Fin ut.arity) : L.SplitTerm :=
  ⟨0, 2, (ut.alpha i).relabel Sum.inr⟩
theorem alphaIdealSplitTerm_def (ut : L.UrsiniTerms) (i : Fin ut.arity) :
    alphaIdealSplitTerm ut i = ⟨0, 2, (ut.alpha i).relabel Sum.inr⟩ := rfl
@[simp, grind =] theorem alphaIdealSplitTerm_paramArity (ut : L.UrsiniTerms) (i : Fin ut.arity) :
    (alphaIdealSplitTerm ut i).paramArity = 0 := rfl
@[simp, grind =] theorem alphaIdealSplitTerm_idealArity (ut : L.UrsiniTerms) (i : Fin ut.arity) :
    (alphaIdealSplitTerm ut i).idealArity = 2 := rfl
@[simp, grind =] theorem eval_alphaIdealSplitTerm (ut : L.UrsiniTerms) (i : Fin ut.arity)
    (x : Fin 0 → M) (y : Fin 2 → M) :
    (alphaIdealSplitTerm ut i).eval x y = ut.evalAlpha i (y 0) (y 1) := by
  rw [SplitTerm.eval_def (alphaIdealSplitTerm ut i) x y]
  change ((ut.alpha i).relabel Sum.inr).realize (Sum.elim x y) = _
  rw [Term.realize_relabel, ut.evalAlpha_def]
  congr 1; funext j; fin_cases j <;> rfl
theorem isIdealTerm_alphaIdealSplitTerm {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) (i : Fin ut.arity) :
    V.IsIdealTerm ut.zero (alphaIdealSplitTerm ut i) :=
  mk_isIdealTerm hut _ fun _ _ hA x ↦
    (eval_alphaIdealSplitTerm ut i x _).trans (hA.alpha_diag i _)
@[simp, grind =] theorem closedSet_alphaIdealSplitTerm_iff (ut : L.UrsiniTerms) (i : Fin ut.arity)
    (H : Set M) : (alphaIdealSplitTerm ut i).ClosedSet H ↔
      ∀ ⦃x y : M⦄, x ∈ H → y ∈ H → ut.evalAlpha i x y ∈ H := by
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x y hx hy ↦ ?_, fun hα x y hy ↦
    (eval_alphaIdealSplitTerm ut i x y).symm ▸ hα (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩
  have h0 := hc Fin.elim0 ![x, y] fun j : Fin 2 ↦ by fin_cases j <;> assumption
  rwa [eval_alphaIdealSplitTerm] at h0
theorem forall_closedSet_alphaIdealSplitTerm_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ i, (alphaIdealSplitTerm ut i).ClosedSet H) ↔ ClosedUnderAlpha ut H := by
  simp only [closedSet_alphaIdealSplitTerm_iff, closedUnderAlpha_iff]

/-- Pure-ideal unary split term `αᵢ(y, 0)`. -/
@[expose] def alphaZeroSplitTerm (ut : L.UrsiniTerms) (i : Fin ut.arity) : L.SplitTerm :=
  ⟨0, 1, (ut.alpha i).subst ![Term.var (Sum.inr 0), ut.zero.relabel Empty.elim]⟩
theorem alphaZeroSplitTerm_def (ut : L.UrsiniTerms) (i : Fin ut.arity) :
    alphaZeroSplitTerm ut i =
      ⟨0, 1, (ut.alpha i).subst ![Term.var (Sum.inr 0), ut.zero.relabel Empty.elim]⟩ := rfl
@[simp, grind =] theorem alphaZeroSplitTerm_paramArity (ut : L.UrsiniTerms) (i : Fin ut.arity) :
    (alphaZeroSplitTerm ut i).paramArity = 0 := rfl
@[simp, grind =] theorem alphaZeroSplitTerm_idealArity (ut : L.UrsiniTerms) (i : Fin ut.arity) :
    (alphaZeroSplitTerm ut i).idealArity = 1 := rfl
@[simp, grind =] theorem eval_alphaZeroSplitTerm (ut : L.UrsiniTerms) (i : Fin ut.arity)
    (x : Fin 0 → M) (y : Fin 1 → M) :
    (alphaZeroSplitTerm ut i).eval x y = ut.evalAlpha i (y 0) (ut.evalZero M) := by
  rw [SplitTerm.eval_def (alphaZeroSplitTerm ut i) x y]
  change ((ut.alpha i).subst ![Term.var (Sum.inr 0), ut.zero.relabel Empty.elim]).realize
    (Sum.elim x y) = _
  rw [realize_alphaSubst, realize_zeroRelabel]; rfl
theorem isIdealTerm_alphaZeroSplitTerm {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) (i : Fin ut.arity) :
    V.IsIdealTerm ut.zero (alphaZeroSplitTerm ut i) :=
  mk_isIdealTerm hut _ fun _ _ hA x ↦
    (eval_alphaZeroSplitTerm ut i x _).trans (hA.alpha_diag i _)
@[simp, grind =] theorem closedSet_alphaZeroSplitTerm_iff (ut : L.UrsiniTerms) (i : Fin ut.arity)
    (H : Set M) : (alphaZeroSplitTerm ut i).ClosedSet H ↔
      ∀ ⦃x : M⦄, x ∈ H → ut.evalAlpha i x (ut.evalZero M) ∈ H := by
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x hx ↦ ?_, fun hα x y hy ↦
    (eval_alphaZeroSplitTerm ut i x y).symm ▸ hα (hy (0 : Fin 1))⟩
  have h0 := hc Fin.elim0 ![x] fun j : Fin 1 ↦ by fin_cases j; exact hx
  rwa [eval_alphaZeroSplitTerm] at h0
theorem forall_closedSet_alphaZeroSplitTerm_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ i, (alphaZeroSplitTerm ut i).ClosedSet H) ↔ ClosedUnderAlphaZero ut H := by
  simp only [closedSet_alphaZeroSplitTerm_iff, closedUnderAlphaZero_iff]

/-- Split term `αᵢ(θ(y₁, …, yₙ, x), θ(yₙ₊₁, …, y₂ₙ, x))` encoding diagonal coset inclusion. -/
@[expose] def alphaDiagThetaSplitTerm (ut : L.UrsiniTerms) (i : Fin ut.arity) : L.SplitTerm :=
  ⟨1, ut.arity + ut.arity, (ut.alpha i).subst
    ![ut.theta.subst (Fin.snoc (fun r ↦ Term.var (Sum.inr (finSumFinEquiv (Sum.inl r))))
        (Term.var (Sum.inl 0))),
      ut.theta.subst (Fin.snoc (fun r ↦ Term.var (Sum.inr (finSumFinEquiv (Sum.inr r))))
        (Term.var (Sum.inl 0)))]⟩
theorem alphaDiagThetaSplitTerm_def (ut : L.UrsiniTerms) (i : Fin ut.arity) :
    alphaDiagThetaSplitTerm ut i = ⟨1, ut.arity + ut.arity, (ut.alpha i).subst
      ![ut.theta.subst (Fin.snoc (fun r ↦ Term.var (Sum.inr (finSumFinEquiv (Sum.inl r))))
          (Term.var (Sum.inl 0))),
        ut.theta.subst (Fin.snoc (fun r ↦ Term.var (Sum.inr (finSumFinEquiv (Sum.inr r))))
          (Term.var (Sum.inl 0)))]⟩ := rfl
@[simp, grind =] theorem alphaDiagThetaSplitTerm_paramArity (ut : L.UrsiniTerms)
    (i : Fin ut.arity) : (alphaDiagThetaSplitTerm ut i).paramArity = 1 := rfl
@[simp, grind =] theorem alphaDiagThetaSplitTerm_idealArity (ut : L.UrsiniTerms)
    (i : Fin ut.arity) : (alphaDiagThetaSplitTerm ut i).idealArity = ut.arity + ut.arity := rfl
@[simp, grind =] theorem eval_alphaDiagThetaSplitTerm (ut : L.UrsiniTerms) (i : Fin ut.arity)
    (x : Fin 1 → M) (y : Fin (ut.arity + ut.arity) → M) :
    (alphaDiagThetaSplitTerm ut i).eval x y =
      ut.evalAlpha i (ut.evalTheta (fun r ↦ y (finSumFinEquiv (Sum.inl r))) (x 0))
        (ut.evalTheta (fun r ↦ y (finSumFinEquiv (Sum.inr r))) (x 0)) := by
  rw [SplitTerm.eval_def (alphaDiagThetaSplitTerm ut i) x y]
  change ((ut.alpha i).subst ![ut.theta.subst _, ut.theta.subst _]).realize (Sum.elim x y) = _
  rw [realize_alphaSubst, realize_thetaSubst, realize_thetaSubst]; rfl
theorem isIdealTerm_alphaDiagThetaSplitTerm {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) (i : Fin ut.arity) :
    V.IsIdealTerm ut.zero (alphaDiagThetaSplitTerm ut i) :=
  mk_isIdealTerm hut _ fun A _ hA x ↦ by
    refine (eval_alphaDiagThetaSplitTerm ut i x _).trans ?_
    rw [hA.theta_zero, hA.alpha_diag]
@[simp, grind =] theorem closedSet_alphaDiagThetaSplitTerm_iff (ut : L.UrsiniTerms)
    (i : Fin ut.arity) (H : Set M) :
    (alphaDiagThetaSplitTerm ut i).ClosedSet H ↔
      ∀ (a : M) (h h' : Fin ut.arity → M), (∀ r, h r ∈ H) → (∀ r, h' r ∈ H) →
        ut.evalAlpha i (ut.evalTheta h a) (ut.evalTheta h' a) ∈ H := by
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a h h' hh hh' ↦ ?_, fun hforall x y hy ↦
    (eval_alphaDiagThetaSplitTerm ut i x y).symm ▸
      hforall (x (0 : Fin 1)) _ _ (fun _ ↦ hy _) (fun _ ↦ hy _)⟩
  let y : Fin (ut.arity + ut.arity) → M := Sum.elim h h' ∘ finSumFinEquiv.symm
  have hy : ∀ k : Fin (ut.arity + ut.arity), y k ∈ H := fun k ↦ by
    rcases hk : finSumFinEquiv.symm k with r | r <;> simp [y, hk, hh, hh']
  have h0 := hc ![a] y hy
  rw [eval_alphaDiagThetaSplitTerm] at h0
  simpa only [y, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero] using h0
theorem forall_closedSet_alphaDiagThetaSplitTerm_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ i, (alphaDiagThetaSplitTerm ut i).ClosedSet H) ↔ AlphaThetaDiagSub ut H := by
  rw [alphaThetaDiagSub_iff_forall]; simp only [closedSet_alphaDiagThetaSplitTerm_iff]
  exact ⟨fun h a i ↦ h i a, fun h i a ↦ h a i⟩

/-- Split term `αᵢ(τ(θ(y₁₁, …, y₁ₙ, x₁), …, θ(yₖ₁, …, yₖₙ, xₖ)), τ(x₁, …, xₖ))` for a `k`-ary
term `τ`. -/
@[expose] def alphaTermMultiThetaSplitTerm (ut : L.UrsiniTerms) {k : ℕ} (τ : L.Term (Fin k))
    (i : Fin ut.arity) : L.SplitTerm :=
  ⟨k, k * ut.arity, (ut.alpha i).subst
    ![τ.subst fun r ↦ ut.theta.subst
        (Fin.snoc (fun s ↦ Term.var (Sum.inr (finProdFinEquiv (r, s)))) (Term.var (Sum.inl r))),
      τ.relabel Sum.inl]⟩
theorem alphaTermMultiThetaSplitTerm_def (ut : L.UrsiniTerms) {k : ℕ} (τ : L.Term (Fin k))
    (i : Fin ut.arity) : alphaTermMultiThetaSplitTerm ut τ i =
      ⟨k, k * ut.arity, (ut.alpha i).subst
        ![τ.subst fun r ↦ ut.theta.subst
            (Fin.snoc (fun s ↦ Term.var (Sum.inr (finProdFinEquiv (r, s))))
              (Term.var (Sum.inl r))),
          τ.relabel Sum.inl]⟩ := rfl
@[simp, grind =] theorem alphaTermMultiThetaSplitTerm_paramArity (ut : L.UrsiniTerms) {k : ℕ}
    (τ : L.Term (Fin k)) (i : Fin ut.arity) :
    (alphaTermMultiThetaSplitTerm ut τ i).paramArity = k := rfl
@[simp, grind =] theorem alphaTermMultiThetaSplitTerm_idealArity (ut : L.UrsiniTerms) {k : ℕ}
    (τ : L.Term (Fin k)) (i : Fin ut.arity) :
    (alphaTermMultiThetaSplitTerm ut τ i).idealArity = k * ut.arity := rfl
@[simp, grind =] theorem eval_alphaTermMultiThetaSplitTerm (ut : L.UrsiniTerms) {k : ℕ}
    (τ : L.Term (Fin k)) (i : Fin ut.arity) (x : Fin k → M) (y : Fin (k * ut.arity) → M) :
    (alphaTermMultiThetaSplitTerm ut τ i).eval x y =
      ut.evalAlpha i (τ.realize fun r ↦ ut.evalTheta (fun s ↦ y (finProdFinEquiv (r, s))) (x r))
        (τ.realize x) := by
  rw [SplitTerm.eval_def (alphaTermMultiThetaSplitTerm ut τ i) x y]
  change ((ut.alpha i).subst ![τ.subst _, τ.relabel Sum.inl]).realize (Sum.elim x y) = _
  rw [realize_alphaSubst, Term.realize_subst, Term.realize_relabel]
  have h1 : (fun r : Fin k ↦ (ut.theta.subst
      (Fin.snoc (fun s ↦ Term.var (Sum.inr (finProdFinEquiv (r, s))))
        (Term.var (Sum.inl r)))).realize (Sum.elim x y)) =
      (fun r ↦ ut.evalTheta (fun s ↦ y (finProdFinEquiv (r, s))) (x r)) :=
    funext fun r ↦ realize_thetaSubst ut _ _ _
  rw [h1]; rfl
theorem isIdealTerm_alphaTermMultiThetaSplitTerm {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) {k : ℕ} (τ : L.Term (Fin k)) (i : Fin ut.arity) :
    V.IsIdealTerm ut.zero (alphaTermMultiThetaSplitTerm ut τ i) :=
  mk_isIdealTerm hut _ fun A _ hA (x : Fin k → A) ↦ by
    refine (eval_alphaTermMultiThetaSplitTerm ut τ i x _).trans ?_
    have hx : (fun r : Fin k ↦ ut.evalTheta (fun _ ↦ ut.evalZero A) (x r)) = x :=
      funext fun r ↦ hA.theta_zero (x r)
    rw [hx, hA.alpha_diag]
@[simp, grind =] theorem closedSet_alphaTermMultiThetaSplitTerm_iff (ut : L.UrsiniTerms) {k : ℕ}
    (τ : L.Term (Fin k)) (i : Fin ut.arity) (H : Set M) :
    (alphaTermMultiThetaSplitTerm ut τ i).ClosedSet H ↔
      ∀ (a : Fin k → M) (h : Fin k → Fin ut.arity → M), (∀ r s, h r s ∈ H) →
        ut.evalAlpha i (τ.realize fun r ↦ ut.evalTheta (h r) (a r)) (τ.realize a) ∈ H := by
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a h hh ↦ ?_, fun hforall (x : Fin k → M) (y : Fin (k * ut.arity) → M) hy ↦
    (eval_alphaTermMultiThetaSplitTerm ut τ i x y).symm ▸
      hforall x (fun r s ↦ y (finProdFinEquiv (r, s))) fun _ _ ↦ hy _⟩
  let y : Fin (k * ut.arity) → M :=
    fun p ↦ h (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  have h0 := hc a y fun p : Fin (k * ut.arity) ↦ hh _ _
  rw [eval_alphaTermMultiThetaSplitTerm] at h0
  simpa only [y, Equiv.symm_apply_apply] using h0
theorem forall_closedSet_alphaTermMultiThetaSplitTerm_iff (ut : L.UrsiniTerms) {k : ℕ}
    (τ : L.Term (Fin k)) (H : Set M) :
    (∀ i, (alphaTermMultiThetaSplitTerm ut τ i).ClosedSet H) ↔
      AlphaOpThetaSub ut (fun a ↦ τ.realize a) H := by
  simp only [closedSet_alphaTermMultiThetaSplitTerm_iff, alphaOpThetaSub_iff_forall]

/-- Multi-coordinate coset split term specialized to a signature function symbol `f`. -/
@[expose] def alphaFunMultiThetaSplitTerm (ut : L.UrsiniTerms) {k : ℕ} (f : L.Functions k)
    (i : Fin ut.arity) : L.SplitTerm :=
  alphaTermMultiThetaSplitTerm ut (Term.func f Term.var) i
theorem alphaFunMultiThetaSplitTerm_def (ut : L.UrsiniTerms) {k : ℕ} (f : L.Functions k)
    (i : Fin ut.arity) : alphaFunMultiThetaSplitTerm ut f i =
      alphaTermMultiThetaSplitTerm ut (Term.func f Term.var) i := rfl
@[simp, grind =] theorem alphaFunMultiThetaSplitTerm_paramArity (ut : L.UrsiniTerms) {k : ℕ}
    (f : L.Functions k) (i : Fin ut.arity) :
    (alphaFunMultiThetaSplitTerm ut f i).paramArity = k := rfl
@[simp, grind =] theorem alphaFunMultiThetaSplitTerm_idealArity (ut : L.UrsiniTerms) {k : ℕ}
    (f : L.Functions k) (i : Fin ut.arity) :
    (alphaFunMultiThetaSplitTerm ut f i).idealArity = k * ut.arity := rfl
@[simp, grind =] theorem eval_alphaFunMultiThetaSplitTerm (ut : L.UrsiniTerms) {k : ℕ}
    (f : L.Functions k) (i : Fin ut.arity) (x : Fin k → M) (y : Fin (k * ut.arity) → M) :
    (alphaFunMultiThetaSplitTerm ut f i).eval x y =
      ut.evalAlpha i
        (Structure.funMap f fun r ↦ ut.evalTheta (fun s ↦ y (finProdFinEquiv (r, s))) (x r))
        (Structure.funMap f x) :=
  (eval_alphaTermMultiThetaSplitTerm ut (Term.func f Term.var) i x y).trans (by simp)
theorem isIdealTerm_alphaFunMultiThetaSplitTerm {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) {k : ℕ} (f : L.Functions k) (i : Fin ut.arity) :
    V.IsIdealTerm ut.zero (alphaFunMultiThetaSplitTerm ut f i) :=
  isIdealTerm_alphaTermMultiThetaSplitTerm hut (Term.func f Term.var) i
@[simp, grind =] theorem closedSet_alphaFunMultiThetaSplitTerm_iff (ut : L.UrsiniTerms) {k : ℕ}
    (f : L.Functions k) (i : Fin ut.arity) (H : Set M) :
    (alphaFunMultiThetaSplitTerm ut f i).ClosedSet H ↔
      ∀ (a : Fin k → M) (h : Fin k → Fin ut.arity → M), (∀ r s, h r s ∈ H) →
        ut.evalAlpha i (Structure.funMap f fun r ↦ ut.evalTheta (h r) (a r))
          (Structure.funMap f a) ∈ H :=
  (closedSet_alphaTermMultiThetaSplitTerm_iff ut (Term.func f Term.var) i H).trans (by simp)
theorem forall_closedSet_alphaFunMultiThetaSplitTerm_iff (ut : L.UrsiniTerms) {k : ℕ}
    (f : L.Functions k) (H : Set M) :
    (∀ i, (alphaFunMultiThetaSplitTerm ut f i).ClosedSet H) ↔
      AlphaOpThetaSub ut (Structure.funMap f) H := by
  simp only [closedSet_alphaFunMultiThetaSplitTerm_iff, alphaOpThetaSub_iff_forall]
theorem forall_fun_closedSet_alphaFunMultiThetaSplitTerm_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ ⦃k : ℕ⦄ (f : L.Functions k) (i : Fin ut.arity),
      (alphaFunMultiThetaSplitTerm ut f i).ClosedSet H) ↔ AlphaFunThetaSub ut H := by
  simp only [forall_closedSet_alphaFunMultiThetaSplitTerm_iff, alphaFunThetaSub_iff]

/-- Multi-coordinate coset split term specialized to `ut.theta`. -/
@[expose] def alphaThetaMultiThetaSplitTerm (ut : L.UrsiniTerms) (i : Fin ut.arity) :
    L.SplitTerm := alphaTermMultiThetaSplitTerm ut ut.theta i
theorem alphaThetaMultiThetaSplitTerm_def (ut : L.UrsiniTerms) (i : Fin ut.arity) :
    alphaThetaMultiThetaSplitTerm ut i = alphaTermMultiThetaSplitTerm ut ut.theta i := rfl
@[simp, grind =] theorem alphaThetaMultiThetaSplitTerm_paramArity (ut : L.UrsiniTerms)
    (i : Fin ut.arity) : (alphaThetaMultiThetaSplitTerm ut i).paramArity = ut.arity + 1 := rfl
@[simp, grind =] theorem alphaThetaMultiThetaSplitTerm_idealArity (ut : L.UrsiniTerms)
    (i : Fin ut.arity) :
    (alphaThetaMultiThetaSplitTerm ut i).idealArity = (ut.arity + 1) * ut.arity := rfl
@[simp, grind =] theorem eval_alphaThetaMultiThetaSplitTerm (ut : L.UrsiniTerms) (i : Fin ut.arity)
    (x : Fin (ut.arity + 1) → M) (y : Fin ((ut.arity + 1) * ut.arity) → M) :
    (alphaThetaMultiThetaSplitTerm ut i).eval x y =
      ut.evalAlpha i
        (ut.theta.realize fun r ↦ ut.evalTheta (fun s ↦ y (finProdFinEquiv (r, s))) (x r))
        (ut.theta.realize x) := eval_alphaTermMultiThetaSplitTerm ut ut.theta i x y
theorem isIdealTerm_alphaThetaMultiThetaSplitTerm {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) (i : Fin ut.arity) :
    V.IsIdealTerm ut.zero (alphaThetaMultiThetaSplitTerm ut i) :=
  isIdealTerm_alphaTermMultiThetaSplitTerm hut ut.theta i
@[simp, grind =] theorem closedSet_alphaThetaMultiThetaSplitTerm_iff (ut : L.UrsiniTerms)
    (i : Fin ut.arity) (H : Set M) :
    (alphaThetaMultiThetaSplitTerm ut i).ClosedSet H ↔
      ∀ (a : Fin (ut.arity + 1) → M) (h : Fin (ut.arity + 1) → Fin ut.arity → M),
        (∀ r s, h r s ∈ H) →
          ut.evalAlpha i (ut.theta.realize fun r ↦ ut.evalTheta (h r) (a r))
            (ut.theta.realize a) ∈ H := closedSet_alphaTermMultiThetaSplitTerm_iff ut ut.theta i H
theorem forall_closedSet_alphaThetaMultiThetaSplitTerm_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ i, (alphaThetaMultiThetaSplitTerm ut i).ClosedSet H) ↔ AlphaThetaOpSub ut H :=
  (forall_closedSet_alphaTermMultiThetaSplitTerm_iff ut ut.theta H).trans
    (alphaThetaOpSub_iff ut H).symm

/-- Multi-coordinate coset split term specialized to `ut.alpha j`. -/
@[expose] def alphaAlphaMultiThetaSplitTerm (ut : L.UrsiniTerms) (j i : Fin ut.arity) :
    L.SplitTerm := alphaTermMultiThetaSplitTerm ut (ut.alpha j) i
theorem alphaAlphaMultiThetaSplitTerm_def (ut : L.UrsiniTerms) (j i : Fin ut.arity) :
    alphaAlphaMultiThetaSplitTerm ut j i = alphaTermMultiThetaSplitTerm ut (ut.alpha j) i := rfl
@[simp, grind =] theorem alphaAlphaMultiThetaSplitTerm_paramArity (ut : L.UrsiniTerms)
    (j i : Fin ut.arity) : (alphaAlphaMultiThetaSplitTerm ut j i).paramArity = 2 := rfl
@[simp, grind =] theorem alphaAlphaMultiThetaSplitTerm_idealArity (ut : L.UrsiniTerms)
    (j i : Fin ut.arity) : (alphaAlphaMultiThetaSplitTerm ut j i).idealArity = 2 * ut.arity := rfl
@[simp, grind =] theorem eval_alphaAlphaMultiThetaSplitTerm (ut : L.UrsiniTerms)
    (j i : Fin ut.arity) (x : Fin 2 → M) (y : Fin (2 * ut.arity) → M) :
    (alphaAlphaMultiThetaSplitTerm ut j i).eval x y =
      ut.evalAlpha i
        ((ut.alpha j).realize fun r ↦ ut.evalTheta (fun s ↦ y (finProdFinEquiv (r, s))) (x r))
        ((ut.alpha j).realize x) := eval_alphaTermMultiThetaSplitTerm ut (ut.alpha j) i x y
theorem isIdealTerm_alphaAlphaMultiThetaSplitTerm {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) (j i : Fin ut.arity) :
    V.IsIdealTerm ut.zero (alphaAlphaMultiThetaSplitTerm ut j i) :=
  isIdealTerm_alphaTermMultiThetaSplitTerm hut (ut.alpha j) i
@[simp, grind =] theorem closedSet_alphaAlphaMultiThetaSplitTerm_iff (ut : L.UrsiniTerms)
    (j i : Fin ut.arity) (H : Set M) :
    (alphaAlphaMultiThetaSplitTerm ut j i).ClosedSet H ↔
      ∀ (a : Fin 2 → M) (h : Fin 2 → Fin ut.arity → M), (∀ r s, h r s ∈ H) →
        ut.evalAlpha i ((ut.alpha j).realize fun r ↦ ut.evalTheta (h r) (a r))
          ((ut.alpha j).realize a) ∈ H :=
  closedSet_alphaTermMultiThetaSplitTerm_iff ut (ut.alpha j) i H
theorem forall_closedSet_alphaAlphaMultiThetaSplitTerm_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ j i, (alphaAlphaMultiThetaSplitTerm ut j i).ClosedSet H) ↔ AlphaAlphaOpSub ut H := by
  simp only [closedSet_alphaAlphaMultiThetaSplitTerm_iff, alphaAlphaOpSub_iff_forall]

/-- Single-coordinate coset split term `αᵢ(τ(x₁, …, θ(y₁, …, yₙ, xⱼ), …, xₖ), τ(x₁, …, xₖ))` for
a `k`-ary term `τ`. -/
@[expose] def alphaTermSingleThetaSplitTerm (ut : L.UrsiniTerms) {k : ℕ} (τ : L.Term (Fin k))
    (i : Fin ut.arity) (j : Fin k) : L.SplitTerm :=
  ⟨k, ut.arity, (ut.alpha i).subst
    ![τ.subst (Function.update (fun r : Fin k ↦ Term.var (Sum.inl r)) j
        (ut.theta.subst (Fin.snoc (fun s ↦ Term.var (Sum.inr s)) (Term.var (Sum.inl j))))),
      τ.relabel Sum.inl]⟩
theorem alphaTermSingleThetaSplitTerm_def (ut : L.UrsiniTerms) {k : ℕ} (τ : L.Term (Fin k))
    (i : Fin ut.arity) (j : Fin k) : alphaTermSingleThetaSplitTerm ut τ i j =
      ⟨k, ut.arity, (ut.alpha i).subst
        ![τ.subst (Function.update (fun r : Fin k ↦ Term.var (Sum.inl r)) j
            (ut.theta.subst (Fin.snoc (fun s ↦ Term.var (Sum.inr s)) (Term.var (Sum.inl j))))),
          τ.relabel Sum.inl]⟩ := rfl
@[simp, grind =] theorem alphaTermSingleThetaSplitTerm_paramArity (ut : L.UrsiniTerms) {k : ℕ}
    (τ : L.Term (Fin k)) (i : Fin ut.arity) (j : Fin k) :
    (alphaTermSingleThetaSplitTerm ut τ i j).paramArity = k := rfl
@[simp, grind =] theorem alphaTermSingleThetaSplitTerm_idealArity (ut : L.UrsiniTerms) {k : ℕ}
    (τ : L.Term (Fin k)) (i : Fin ut.arity) (j : Fin k) :
    (alphaTermSingleThetaSplitTerm ut τ i j).idealArity = ut.arity := rfl
@[simp, grind =] theorem eval_alphaTermSingleThetaSplitTerm (ut : L.UrsiniTerms) {k : ℕ}
    (τ : L.Term (Fin k)) (i : Fin ut.arity) (j : Fin k) (x : Fin k → M) (y : Fin ut.arity → M) :
    (alphaTermSingleThetaSplitTerm ut τ i j).eval x y =
      ut.evalAlpha i (τ.realize (Function.update x j (ut.evalTheta y (x j)))) (τ.realize x) := by
  rw [SplitTerm.eval_def (alphaTermSingleThetaSplitTerm ut τ i j) x y]
  change ((ut.alpha i).subst ![τ.subst _, τ.relabel Sum.inl]).realize (Sum.elim x y) = _
  rw [realize_alphaSubst, Term.realize_subst, Term.realize_relabel]
  have hupd : (fun r : Fin k ↦ (Function.update (fun r : Fin k ↦ Term.var (Sum.inl r)) j
      (ut.theta.subst (Fin.snoc (fun s ↦ Term.var (Sum.inr s)) (Term.var (Sum.inl j)))) r).realize
        (Sum.elim x y)) = Function.update x j (ut.evalTheta y (x j)) := by
    funext r; by_cases hr : r = j
    · subst hr; simp only [Function.update_self]; exact realize_thetaSubst ut _ _ _
    · simp [Function.update_of_ne hr]
  rw [hupd]; rfl
theorem isIdealTerm_alphaTermSingleThetaSplitTerm {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) {k : ℕ} (τ : L.Term (Fin k)) (i : Fin ut.arity)
    (j : Fin k) : V.IsIdealTerm ut.zero (alphaTermSingleThetaSplitTerm ut τ i j) :=
  mk_isIdealTerm hut _ fun A _ hA (x : Fin k → A) ↦ by
    refine (eval_alphaTermSingleThetaSplitTerm ut τ i j x
      (fun _ : Fin ut.arity ↦ ut.evalZero A)).trans ?_
    rw [hA.theta_zero, Function.update_eq_self, hA.alpha_diag]
@[simp, grind =] theorem closedSet_alphaTermSingleThetaSplitTerm_iff (ut : L.UrsiniTerms) {k : ℕ}
    (τ : L.Term (Fin k)) (i : Fin ut.arity) (j : Fin k) (H : Set M) :
    (alphaTermSingleThetaSplitTerm ut τ i j).ClosedSet H ↔
      ∀ (a : Fin k → M) (h : Fin ut.arity → M), (∀ s, h s ∈ H) →
        ut.evalAlpha i (τ.realize (Function.update a j (ut.evalTheta h (a j))))
          (τ.realize a) ∈ H := by
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a h hh ↦ ?_, fun hforall (x : Fin k → M) (y : Fin ut.arity → M) hy ↦
    (eval_alphaTermSingleThetaSplitTerm ut τ i j x y).symm ▸ hforall x y hy⟩
  have h0 := hc a h hh
  rwa [eval_alphaTermSingleThetaSplitTerm] at h0
theorem forall_closedSet_alphaTermSingleThetaSplitTerm_iff (ut : L.UrsiniTerms) {k : ℕ}
    (τ : L.Term (Fin k)) (H : Set M) :
    (∀ (i : Fin ut.arity) (j : Fin k), (alphaTermSingleThetaSplitTerm ut τ i j).ClosedSet H) ↔
      AlphaOpSingleThetaSub ut (fun a ↦ τ.realize a) H := by
  simp only [closedSet_alphaTermSingleThetaSplitTerm_iff, alphaOpSingleThetaSub_iff_forall]

/-- Single-coordinate coset split term specialized to a signature function symbol `f`. -/
@[expose] def alphaFunSingleThetaSplitTerm (ut : L.UrsiniTerms) {k : ℕ} (f : L.Functions k)
    (i : Fin ut.arity) (j : Fin k) : L.SplitTerm :=
  alphaTermSingleThetaSplitTerm ut (Term.func f Term.var) i j
theorem alphaFunSingleThetaSplitTerm_def (ut : L.UrsiniTerms) {k : ℕ} (f : L.Functions k)
    (i : Fin ut.arity) (j : Fin k) : alphaFunSingleThetaSplitTerm ut f i j =
      alphaTermSingleThetaSplitTerm ut (Term.func f Term.var) i j := rfl
@[simp, grind =] theorem alphaFunSingleThetaSplitTerm_paramArity (ut : L.UrsiniTerms) {k : ℕ}
    (f : L.Functions k) (i : Fin ut.arity) (j : Fin k) :
    (alphaFunSingleThetaSplitTerm ut f i j).paramArity = k := rfl
@[simp, grind =] theorem alphaFunSingleThetaSplitTerm_idealArity (ut : L.UrsiniTerms) {k : ℕ}
    (f : L.Functions k) (i : Fin ut.arity) (j : Fin k) :
    (alphaFunSingleThetaSplitTerm ut f i j).idealArity = ut.arity := rfl
@[simp, grind =] theorem eval_alphaFunSingleThetaSplitTerm (ut : L.UrsiniTerms) {k : ℕ}
    (f : L.Functions k) (i : Fin ut.arity) (j : Fin k) (x : Fin k → M) (y : Fin ut.arity → M) :
    (alphaFunSingleThetaSplitTerm ut f i j).eval x y =
      ut.evalAlpha i (Structure.funMap f (Function.update x j (ut.evalTheta y (x j))))
        (Structure.funMap f x) := by
  refine (eval_alphaTermSingleThetaSplitTerm ut (Term.func f Term.var) i j x y).trans ?_
  simp only [Term.realize_func, Term.realize_var]
theorem isIdealTerm_alphaFunSingleThetaSplitTerm {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) {k : ℕ} (f : L.Functions k) (i : Fin ut.arity)
    (j : Fin k) : V.IsIdealTerm ut.zero (alphaFunSingleThetaSplitTerm ut f i j) :=
  isIdealTerm_alphaTermSingleThetaSplitTerm hut (Term.func f Term.var) i j
@[simp, grind =] theorem closedSet_alphaFunSingleThetaSplitTerm_iff (ut : L.UrsiniTerms) {k : ℕ}
    (f : L.Functions k) (i : Fin ut.arity) (j : Fin k) (H : Set M) :
    (alphaFunSingleThetaSplitTerm ut f i j).ClosedSet H ↔
      ∀ (a : Fin k → M) (h : Fin ut.arity → M), (∀ s, h s ∈ H) →
        ut.evalAlpha i (Structure.funMap f (Function.update a j (ut.evalTheta h (a j))))
          (Structure.funMap f a) ∈ H := by
  refine (closedSet_alphaTermSingleThetaSplitTerm_iff ut (Term.func f Term.var) i j H).trans ?_
  simp only [Term.realize_func, Term.realize_var]
theorem forall_closedSet_alphaFunSingleThetaSplitTerm_iff (ut : L.UrsiniTerms) {k : ℕ}
    (f : L.Functions k) (H : Set M) :
    (∀ (i : Fin ut.arity) (j : Fin k), (alphaFunSingleThetaSplitTerm ut f i j).ClosedSet H) ↔
      AlphaOpSingleThetaSub ut (Structure.funMap f) H := by
  simp only [closedSet_alphaFunSingleThetaSplitTerm_iff, alphaOpSingleThetaSub_iff_forall]
theorem forall_fun_closedSet_alphaFunSingleThetaSplitTerm_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ ⦃k : ℕ⦄ (f : L.Functions k) (i : Fin ut.arity) (j : Fin k),
      (alphaFunSingleThetaSplitTerm ut f i j).ClosedSet H) ↔ AlphaFunSingleThetaSub ut H := by
  simp only [forall_closedSet_alphaFunSingleThetaSplitTerm_iff, alphaFunSingleThetaSub_iff]

/-- Pure-ideal split term `f(y₁, …, yₖ)` for a signature function symbol `f`. -/
@[expose] def funIdealSplitTerm {k : ℕ} (f : L.Functions k) : L.SplitTerm :=
  ⟨0, k, Term.func f fun r ↦ Term.var (Sum.inr r)⟩
theorem funIdealSplitTerm_def {k : ℕ} (f : L.Functions k) :
    funIdealSplitTerm f = ⟨0, k, Term.func f fun r ↦ Term.var (Sum.inr r)⟩ := rfl
@[simp, grind =] theorem funIdealSplitTerm_paramArity {k : ℕ} (f : L.Functions k) :
    (funIdealSplitTerm f).paramArity = 0 := rfl
@[simp, grind =] theorem funIdealSplitTerm_idealArity {k : ℕ} (f : L.Functions k) :
    (funIdealSplitTerm f).idealArity = k := rfl
@[simp, grind =] theorem eval_funIdealSplitTerm {k : ℕ} (f : L.Functions k) (x : Fin 0 → M)
    (y : Fin k → M) : (funIdealSplitTerm f).eval x y = Structure.funMap f y := by
  rw [SplitTerm.eval_def (funIdealSplitTerm f) x y]
  change (Term.func f fun r ↦ Term.var (Sum.inr r)).realize (Sum.elim x y) = _
  simp only [Term.realize_func, Term.realize_var, Sum.elim_inr]
theorem isIdealTerm_funIdealSplitTerm {V : L.Variety} {c : L.Term Empty} (hc : V.IsPointed c)
    {k : ℕ} (f : L.Functions k) : V.IsIdealTerm c (funIdealSplitTerm f) :=
  (Variety.isIdealTerm_iff V c _).mpr fun A _ hA ↦
    (SplitTerm.isIdealTermIn_iff _ c A).mpr fun (x : Fin 0 → A) ↦
      (eval_funIdealSplitTerm f x _).trans (hc.funMap_closedEval f hA)
@[simp, grind =] theorem closedSet_funIdealSplitTerm_iff {k : ℕ} (f : L.Functions k) (H : Set M) :
    (funIdealSplitTerm f).ClosedSet H ↔
      ∀ (y : Fin k → M), (∀ r, y r ∈ H) → Structure.funMap f y ∈ H := by
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc y hy ↦ ?_, fun hf (x : Fin 0 → M) (y : Fin k → M) hy ↦
    (eval_funIdealSplitTerm f x y).symm ▸ hf y hy⟩
  have h0 := hc Fin.elim0 y hy
  rwa [eval_funIdealSplitTerm] at h0
theorem forall_closedSet_funIdealSplitTerm_iff (H : Set M) :
    (∀ ⦃k : ℕ⦄ (f : L.Functions k), (funIdealSplitTerm f).ClosedSet H) ↔ IsSubalgebra L H := by
  simp only [closedSet_funIdealSplitTerm_iff, isSubalgebra_iff]

/-- Set of pure-ideal signature terms `{f(y₁, …, yₖ) | k : ℕ, f : L.Functions k}`. -/
def subalgebraSplitTerms (L : Language.{u, v}) : Set L.SplitTerm :=
  {t | ∃ (k : ℕ) (f : L.Functions k), t = funIdealSplitTerm f}
theorem subalgebraSplitTerms_def (L : Language.{u, v}) :
    subalgebraSplitTerms L = {t | ∃ (k : ℕ) (f : L.Functions k), t = funIdealSplitTerm f} := by rfl
@[simp, grind =] theorem mem_subalgebraSplitTerms_iff {t : L.SplitTerm} :
    t ∈ subalgebraSplitTerms L ↔ ∃ (k : ℕ) (f : L.Functions k), t = funIdealSplitTerm f := by rfl
theorem isIdealTerm_of_mem_subalgebraSplitTerms {V : L.Variety} {c : L.Term Empty}
    (hc : V.IsPointed c) {t : L.SplitTerm} (ht : t ∈ subalgebraSplitTerms L) :
    V.IsIdealTerm c t := by
  rcases mem_subalgebraSplitTerms_iff.mp ht with ⟨_, f, rfl⟩
  exact isIdealTerm_funIdealSplitTerm hc f
theorem forall_mem_subalgebraSplitTerms_closedSet_iff (H : Set M) :
    (∀ t ∈ subalgebraSplitTerms L, t.ClosedSet H) ↔ IsSubalgebra L H := by
  rw [← forall_closedSet_funIdealSplitTerm_iff]
  exact ⟨fun h k f ↦ h _ (mem_subalgebraSplitTerms_iff.mpr ⟨k, f, rfl⟩),
    fun h t ht ↦ by rcases mem_subalgebraSplitTerms_iff.mp ht with ⟨_, f, rfl⟩; exact h f⟩

/-- First ideal-determining candidate set of split terms: `θ(y₁, …, yₙ₊₁)`, `αᵢ(y₁, y₂)`, and
multi-coordinate coset terms for `f ∈ L` and `θ`. -/
def idealTermSetI (ut : L.UrsiniTerms) : Set L.SplitTerm :=
  {thetaIdealSplitTerm ut} ∪ Set.range (alphaIdealSplitTerm ut) ∪
    {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity), t = alphaFunMultiThetaSplitTerm ut f i} ∪
    Set.range (alphaThetaMultiThetaSplitTerm ut)
theorem idealTermSetI_def (ut : L.UrsiniTerms) :
    idealTermSetI ut = ({thetaIdealSplitTerm ut} ∪ Set.range (alphaIdealSplitTerm ut) ∪
      {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity),
        t = alphaFunMultiThetaSplitTerm ut f i} ∪
      Set.range (alphaThetaMultiThetaSplitTerm ut)) := by rfl
@[simp, grind =] theorem mem_idealTermSetI_iff {ut : L.UrsiniTerms} {t : L.SplitTerm} :
    t ∈ idealTermSetI ut ↔
      ((t = thetaIdealSplitTerm ut ∨ t ∈ Set.range (alphaIdealSplitTerm ut)) ∨
        ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity), t = alphaFunMultiThetaSplitTerm ut f i) ∨
      t ∈ Set.range (alphaThetaMultiThetaSplitTerm ut) := by rfl
theorem isIdealTerm_of_mem_idealTermSetI {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) {t : L.SplitTerm} (ht : t ∈ idealTermSetI ut) :
    V.IsIdealTerm ut.zero t := by
  rcases mem_idealTermSetI_iff.mp ht with (((rfl | ⟨i, rfl⟩) | ⟨_, f, i, rfl⟩) | ⟨i, rfl⟩)
  exacts [isIdealTerm_thetaIdealSplitTerm hut, isIdealTerm_alphaIdealSplitTerm hut i,
    isIdealTerm_alphaFunMultiThetaSplitTerm hut f i,
    isIdealTerm_alphaThetaMultiThetaSplitTerm hut i]
theorem forall_mem_idealTermSetI_closedSet_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ t ∈ idealTermSetI ut, t.ClosedSet H) ↔ Thm25CondII ut H := by
  simp only [mem_idealTermSetI_iff, thm25CondII_iff, ← closedSet_thetaIdealSplitTerm_iff,
    ← forall_closedSet_alphaIdealSplitTerm_iff,
    ← forall_fun_closedSet_alphaFunMultiThetaSplitTerm_iff,
    ← forall_closedSet_alphaThetaMultiThetaSplitTerm_iff]
  refine ⟨fun h ↦ ⟨h _ (Or.inl (Or.inl (Or.inl rfl))),
    fun i ↦ h _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))),
    fun k f i ↦ h _ (Or.inl (Or.inr ⟨k, f, i, rfl⟩)), fun i ↦ h _ (Or.inr ⟨i, rfl⟩)⟩, ?_⟩
  rintro ⟨hθ, hα, hf, hθop⟩ _ (((rfl | ⟨i, rfl⟩) | ⟨_, f, i, rfl⟩) | ⟨i, rfl⟩)
  exacts [hθ, hα i, hf f i, hθop i]

/-- Second ideal-determining candidate set of split terms: `0`, `θ(y₁, …, yₙ₊₁)`, `αᵢ(y, 0)`,
and multi-coordinate coset terms for `f ∈ L`, `θ`, and `αⱼ`. -/
def idealTermSetII (ut : L.UrsiniTerms) : Set L.SplitTerm :=
  {zeroSplitTerm ut} ∪ {thetaIdealSplitTerm ut} ∪ Set.range (alphaZeroSplitTerm ut) ∪
    {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity), t = alphaFunMultiThetaSplitTerm ut f i} ∪
    Set.range (alphaThetaMultiThetaSplitTerm ut) ∪
    {t | ∃ j i : Fin ut.arity, t = alphaAlphaMultiThetaSplitTerm ut j i}
theorem idealTermSetII_def (ut : L.UrsiniTerms) :
    idealTermSetII ut = ({zeroSplitTerm ut} ∪ {thetaIdealSplitTerm ut} ∪
      Set.range (alphaZeroSplitTerm ut) ∪
      {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity),
        t = alphaFunMultiThetaSplitTerm ut f i} ∪
      Set.range (alphaThetaMultiThetaSplitTerm ut) ∪
      {t | ∃ j i : Fin ut.arity, t = alphaAlphaMultiThetaSplitTerm ut j i}) := by rfl
@[simp, grind =] theorem mem_idealTermSetII_iff {ut : L.UrsiniTerms} {t : L.SplitTerm} :
    t ∈ idealTermSetII ut ↔
      ((((t = zeroSplitTerm ut ∨ t = thetaIdealSplitTerm ut) ∨
          t ∈ Set.range (alphaZeroSplitTerm ut)) ∨
        ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity), t = alphaFunMultiThetaSplitTerm ut f i) ∨
        t ∈ Set.range (alphaThetaMultiThetaSplitTerm ut)) ∨
      ∃ j i : Fin ut.arity, t = alphaAlphaMultiThetaSplitTerm ut j i := by rfl
theorem isIdealTerm_of_mem_idealTermSetII {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) {t : L.SplitTerm} (ht : t ∈ idealTermSetII ut) :
    V.IsIdealTerm ut.zero t := by
  rcases mem_idealTermSetII_iff.mp ht with
    (((((rfl | rfl) | ⟨i, rfl⟩) | ⟨_, f, i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, i, rfl⟩)
  exacts [isIdealTerm_zeroSplitTerm V ut, isIdealTerm_thetaIdealSplitTerm hut,
    isIdealTerm_alphaZeroSplitTerm hut i, isIdealTerm_alphaFunMultiThetaSplitTerm hut f i,
    isIdealTerm_alphaThetaMultiThetaSplitTerm hut i,
    isIdealTerm_alphaAlphaMultiThetaSplitTerm hut j i]
theorem forall_mem_idealTermSetII_closedSet_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ t ∈ idealTermSetII ut, t.ClosedSet H) ↔ Thm25CondIII ut H := by
  simp only [mem_idealTermSetII_iff, thm25CondIII_iff, ← closedSet_zeroSplitTerm_iff,
    ← closedSet_thetaIdealSplitTerm_iff, ← forall_closedSet_alphaZeroSplitTerm_iff,
    ← forall_fun_closedSet_alphaFunMultiThetaSplitTerm_iff,
    ← forall_closedSet_alphaThetaMultiThetaSplitTerm_iff,
    ← forall_closedSet_alphaAlphaMultiThetaSplitTerm_iff]
  refine ⟨fun h ↦ ⟨h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))),
    h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))),
    fun i ↦ h _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))),
    fun k f i ↦ h _ (Or.inl (Or.inl (Or.inr ⟨k, f, i, rfl⟩))),
    fun i ↦ h _ (Or.inl (Or.inr ⟨i, rfl⟩)), fun j i ↦ h _ (Or.inr ⟨j, i, rfl⟩)⟩, ?_⟩
  rintro ⟨hz, hθ, hα0, hf, hθop, hαop⟩ _
    (((((rfl | rfl) | ⟨i, rfl⟩) | ⟨_, f, i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, i, rfl⟩)
  exacts [hz, hθ, hα0 i, hf f i, hθop i, hαop j i]

/-- Third ideal-determining candidate set of split terms: `θ(y₁, …, yₙ₊₁)`, `αᵢ(y, 0)`,
diagonal coset terms, and multi-coordinate coset terms for `f ∈ L`. -/
def idealTermSetIII (ut : L.UrsiniTerms) : Set L.SplitTerm :=
  {thetaIdealSplitTerm ut} ∪ Set.range (alphaZeroSplitTerm ut) ∪
    {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity), t = alphaFunMultiThetaSplitTerm ut f i} ∪
    Set.range (alphaDiagThetaSplitTerm ut)
theorem idealTermSetIII_def (ut : L.UrsiniTerms) :
    idealTermSetIII ut = ({thetaIdealSplitTerm ut} ∪ Set.range (alphaZeroSplitTerm ut) ∪
      {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity),
        t = alphaFunMultiThetaSplitTerm ut f i} ∪
      Set.range (alphaDiagThetaSplitTerm ut)) := by rfl
@[simp, grind =] theorem mem_idealTermSetIII_iff {ut : L.UrsiniTerms} {t : L.SplitTerm} :
    t ∈ idealTermSetIII ut ↔
      ((t = thetaIdealSplitTerm ut ∨ t ∈ Set.range (alphaZeroSplitTerm ut)) ∨
        ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity), t = alphaFunMultiThetaSplitTerm ut f i) ∨
      t ∈ Set.range (alphaDiagThetaSplitTerm ut) := by rfl
theorem isIdealTerm_of_mem_idealTermSetIII {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) {t : L.SplitTerm} (ht : t ∈ idealTermSetIII ut) :
    V.IsIdealTerm ut.zero t := by
  rcases mem_idealTermSetIII_iff.mp ht with (((rfl | ⟨i, rfl⟩) | ⟨_, f, i, rfl⟩) | ⟨i, rfl⟩)
  exacts [isIdealTerm_thetaIdealSplitTerm hut, isIdealTerm_alphaZeroSplitTerm hut i,
    isIdealTerm_alphaFunMultiThetaSplitTerm hut f i, isIdealTerm_alphaDiagThetaSplitTerm hut i]
theorem forall_mem_idealTermSetIII_closedSet_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ t ∈ idealTermSetIII ut, t.ClosedSet H) ↔ Thm25CondIV ut H := by
  simp only [mem_idealTermSetIII_iff, thm25CondIV_iff, ← closedSet_thetaIdealSplitTerm_iff,
    ← forall_closedSet_alphaZeroSplitTerm_iff,
    ← forall_fun_closedSet_alphaFunMultiThetaSplitTerm_iff,
    ← forall_closedSet_alphaDiagThetaSplitTerm_iff]
  refine ⟨fun h ↦ ⟨h _ (Or.inl (Or.inl (Or.inl rfl))),
    fun i ↦ h _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))),
    fun k f i ↦ h _ (Or.inl (Or.inr ⟨k, f, i, rfl⟩)), fun i ↦ h _ (Or.inr ⟨i, rfl⟩)⟩, ?_⟩
  rintro ⟨hθ, hα0, hf, hdiag⟩ _ (((rfl | ⟨i, rfl⟩) | ⟨_, f, i, rfl⟩) | ⟨i, rfl⟩)
  exacts [hθ, hα0 i, hf f i, hdiag i]

/-- Fourth ideal-determining candidate set of split terms: `θ(y₁, …, yₙ₊₁)`, `αᵢ(y, 0)`,
diagonal coset terms, and single-coordinate coset terms for `f ∈ L`. -/
def idealTermSetIV (ut : L.UrsiniTerms) : Set L.SplitTerm :=
  {thetaIdealSplitTerm ut} ∪ Set.range (alphaZeroSplitTerm ut) ∪
    Set.range (alphaDiagThetaSplitTerm ut) ∪
    {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity) (j : Fin k),
      t = alphaFunSingleThetaSplitTerm ut f i j}
theorem idealTermSetIV_def (ut : L.UrsiniTerms) :
    idealTermSetIV ut = ({thetaIdealSplitTerm ut} ∪ Set.range (alphaZeroSplitTerm ut) ∪
      Set.range (alphaDiagThetaSplitTerm ut) ∪
      {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity) (j : Fin k),
        t = alphaFunSingleThetaSplitTerm ut f i j}) := by rfl
@[simp, grind =] theorem mem_idealTermSetIV_iff {ut : L.UrsiniTerms} {t : L.SplitTerm} :
    t ∈ idealTermSetIV ut ↔
      ((t = thetaIdealSplitTerm ut ∨ t ∈ Set.range (alphaZeroSplitTerm ut)) ∨
        t ∈ Set.range (alphaDiagThetaSplitTerm ut)) ∨
      ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity) (j : Fin k),
        t = alphaFunSingleThetaSplitTerm ut f i j := by rfl
theorem isIdealTerm_of_mem_idealTermSetIV {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) {t : L.SplitTerm} (ht : t ∈ idealTermSetIV ut) :
    V.IsIdealTerm ut.zero t := by
  rcases mem_idealTermSetIV_iff.mp ht with (((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨_, f, i, j, rfl⟩)
  exacts [isIdealTerm_thetaIdealSplitTerm hut, isIdealTerm_alphaZeroSplitTerm hut i,
    isIdealTerm_alphaDiagThetaSplitTerm hut i, isIdealTerm_alphaFunSingleThetaSplitTerm hut f i j]
theorem forall_mem_idealTermSetIV_closedSet_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ t ∈ idealTermSetIV ut, t.ClosedSet H) ↔ Thm25CondV ut H := by
  simp only [mem_idealTermSetIV_iff, thm25CondV_iff, ← closedSet_thetaIdealSplitTerm_iff,
    ← forall_closedSet_alphaZeroSplitTerm_iff, ← forall_closedSet_alphaDiagThetaSplitTerm_iff,
    ← forall_fun_closedSet_alphaFunSingleThetaSplitTerm_iff]
  refine ⟨fun h ↦ ⟨h _ (Or.inl (Or.inl (Or.inl rfl))),
    fun i ↦ h _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))),
    fun i ↦ h _ (Or.inl (Or.inr ⟨i, rfl⟩)),
    fun k f i j ↦ h _ (Or.inr ⟨k, f, i, j, rfl⟩)⟩, ?_⟩
  rintro ⟨hθ, hα0, hdiag, hsingle⟩ _ (((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨_, f, i, j, rfl⟩)
  exacts [hθ, hα0 i, hdiag i, hsingle f i j]

/-- First semi-abelian ideal-determining term set replacing pure-ideal Ursini terms by
`subalgebraSplitTerms L`. -/
def semiAbelianTermSetI (ut : L.UrsiniTerms) : Set L.SplitTerm :=
  subalgebraSplitTerms L ∪
    {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity), t = alphaFunMultiThetaSplitTerm ut f i} ∪
    Set.range (alphaThetaMultiThetaSplitTerm ut)
theorem semiAbelianTermSetI_def (ut : L.UrsiniTerms) :
    semiAbelianTermSetI ut = (subalgebraSplitTerms L ∪
      {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity),
        t = alphaFunMultiThetaSplitTerm ut f i} ∪
      Set.range (alphaThetaMultiThetaSplitTerm ut)) := by rfl
@[simp, grind =] theorem mem_semiAbelianTermSetI_iff {ut : L.UrsiniTerms} {t : L.SplitTerm} :
    t ∈ semiAbelianTermSetI ut ↔
      (t ∈ subalgebraSplitTerms L ∨
        ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity), t = alphaFunMultiThetaSplitTerm ut f i) ∨
      t ∈ Set.range (alphaThetaMultiThetaSplitTerm ut) := by rfl
theorem isIdealTerm_of_mem_semiAbelianTermSetI {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) (hc : V.IsPointed ut.zero) {t : L.SplitTerm}
    (ht : t ∈ semiAbelianTermSetI ut) : V.IsIdealTerm ut.zero t := by
  rcases mem_semiAbelianTermSetI_iff.mp ht with ((ht | ⟨_, f, i, rfl⟩) | ⟨i, rfl⟩)
  exacts [isIdealTerm_of_mem_subalgebraSplitTerms hc ht,
    isIdealTerm_alphaFunMultiThetaSplitTerm hut f i,
    isIdealTerm_alphaThetaMultiThetaSplitTerm hut i]
theorem forall_mem_semiAbelianTermSetI_closedSet_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ t ∈ semiAbelianTermSetI ut, t.ClosedSet H) ↔ Thm25SemiAbelianCondII ut H := by
  rw [thm25SemiAbelianCondII_iff, ← forall_mem_subalgebraSplitTerms_closedSet_iff,
    ← forall_fun_closedSet_alphaFunMultiThetaSplitTerm_iff,
    ← forall_closedSet_alphaThetaMultiThetaSplitTerm_iff]
  refine ⟨fun h ↦ ⟨fun t ht ↦ h t (mem_semiAbelianTermSetI_iff.mpr (Or.inl (Or.inl ht))),
    fun k f i ↦ h _ (mem_semiAbelianTermSetI_iff.mpr (Or.inl (Or.inr ⟨k, f, i, rfl⟩))),
    fun i ↦ h _ (mem_semiAbelianTermSetI_iff.mpr (Or.inr ⟨i, rfl⟩))⟩, fun ⟨hS, hf, hθop⟩ t ht ↦ ?_⟩
  rcases mem_semiAbelianTermSetI_iff.mp ht with ((ht | ⟨_, f, i, rfl⟩) | ⟨i, rfl⟩)
  exacts [hS t ht, hf f i, hθop i]

/-- Second semi-abelian ideal-determining term set replacing pure-ideal Ursini terms by
`subalgebraSplitTerms L`. -/
def semiAbelianTermSetII (ut : L.UrsiniTerms) : Set L.SplitTerm :=
  subalgebraSplitTerms L ∪
    {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity), t = alphaFunMultiThetaSplitTerm ut f i} ∪
    Set.range (alphaThetaMultiThetaSplitTerm ut) ∪
    {t | ∃ j i : Fin ut.arity, t = alphaAlphaMultiThetaSplitTerm ut j i}
theorem semiAbelianTermSetII_def (ut : L.UrsiniTerms) :
    semiAbelianTermSetII ut = (subalgebraSplitTerms L ∪
      {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity),
        t = alphaFunMultiThetaSplitTerm ut f i} ∪
      Set.range (alphaThetaMultiThetaSplitTerm ut) ∪
      {t | ∃ j i : Fin ut.arity, t = alphaAlphaMultiThetaSplitTerm ut j i}) := by rfl
@[simp, grind =] theorem mem_semiAbelianTermSetII_iff {ut : L.UrsiniTerms} {t : L.SplitTerm} :
    t ∈ semiAbelianTermSetII ut ↔
      ((t ∈ subalgebraSplitTerms L ∨
          ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity),
            t = alphaFunMultiThetaSplitTerm ut f i) ∨
        t ∈ Set.range (alphaThetaMultiThetaSplitTerm ut)) ∨
      ∃ j i : Fin ut.arity, t = alphaAlphaMultiThetaSplitTerm ut j i := by rfl
theorem isIdealTerm_of_mem_semiAbelianTermSetII {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) (hc : V.IsPointed ut.zero) {t : L.SplitTerm}
    (ht : t ∈ semiAbelianTermSetII ut) : V.IsIdealTerm ut.zero t := by
  rcases mem_semiAbelianTermSetII_iff.mp ht with (((ht | ⟨_, f, i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, i, rfl⟩)
  exacts [isIdealTerm_of_mem_subalgebraSplitTerms hc ht,
    isIdealTerm_alphaFunMultiThetaSplitTerm hut f i,
    isIdealTerm_alphaThetaMultiThetaSplitTerm hut i,
    isIdealTerm_alphaAlphaMultiThetaSplitTerm hut j i]
theorem forall_mem_semiAbelianTermSetII_closedSet_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ t ∈ semiAbelianTermSetII ut, t.ClosedSet H) ↔ Thm25SemiAbelianCondIII ut H := by
  rw [thm25SemiAbelianCondIII_iff, ← forall_mem_subalgebraSplitTerms_closedSet_iff,
    ← forall_fun_closedSet_alphaFunMultiThetaSplitTerm_iff,
    ← forall_closedSet_alphaThetaMultiThetaSplitTerm_iff,
    ← forall_closedSet_alphaAlphaMultiThetaSplitTerm_iff]
  refine ⟨fun h ↦ ⟨fun t ht ↦ h t (mem_semiAbelianTermSetII_iff.mpr (Or.inl (Or.inl (Or.inl ht)))),
    fun k f i ↦ h _ (mem_semiAbelianTermSetII_iff.mpr (Or.inl (Or.inl (Or.inr ⟨k, f, i, rfl⟩)))),
    fun i ↦ h _ (mem_semiAbelianTermSetII_iff.mpr (Or.inl (Or.inr ⟨i, rfl⟩))),
    fun j i ↦ h _ (mem_semiAbelianTermSetII_iff.mpr (Or.inr ⟨j, i, rfl⟩))⟩,
    fun ⟨hS, hf, hθop, hαop⟩ t ht ↦ ?_⟩
  rcases mem_semiAbelianTermSetII_iff.mp ht with (((ht | ⟨_, f, i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, i, rfl⟩)
  exacts [hS t ht, hf f i, hθop i, hαop j i]

/-- Third semi-abelian ideal-determining term set replacing pure-ideal Ursini terms by
`subalgebraSplitTerms L`. -/
def semiAbelianTermSetIII (ut : L.UrsiniTerms) : Set L.SplitTerm :=
  subalgebraSplitTerms L ∪
    {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity), t = alphaFunMultiThetaSplitTerm ut f i} ∪
    Set.range (alphaDiagThetaSplitTerm ut)
theorem semiAbelianTermSetIII_def (ut : L.UrsiniTerms) :
    semiAbelianTermSetIII ut = (subalgebraSplitTerms L ∪
      {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity),
        t = alphaFunMultiThetaSplitTerm ut f i} ∪
      Set.range (alphaDiagThetaSplitTerm ut)) := by rfl
@[simp, grind =] theorem mem_semiAbelianTermSetIII_iff {ut : L.UrsiniTerms} {t : L.SplitTerm} :
    t ∈ semiAbelianTermSetIII ut ↔
      (t ∈ subalgebraSplitTerms L ∨
        ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity), t = alphaFunMultiThetaSplitTerm ut f i) ∨
      t ∈ Set.range (alphaDiagThetaSplitTerm ut) := by rfl
theorem isIdealTerm_of_mem_semiAbelianTermSetIII {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) (hc : V.IsPointed ut.zero) {t : L.SplitTerm}
    (ht : t ∈ semiAbelianTermSetIII ut) : V.IsIdealTerm ut.zero t := by
  rcases mem_semiAbelianTermSetIII_iff.mp ht with ((ht | ⟨_, f, i, rfl⟩) | ⟨i, rfl⟩)
  exacts [isIdealTerm_of_mem_subalgebraSplitTerms hc ht,
    isIdealTerm_alphaFunMultiThetaSplitTerm hut f i, isIdealTerm_alphaDiagThetaSplitTerm hut i]
theorem forall_mem_semiAbelianTermSetIII_closedSet_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ t ∈ semiAbelianTermSetIII ut, t.ClosedSet H) ↔ Thm25SemiAbelianCondIV ut H := by
  rw [thm25SemiAbelianCondIV_iff, ← forall_mem_subalgebraSplitTerms_closedSet_iff,
    ← forall_fun_closedSet_alphaFunMultiThetaSplitTerm_iff,
    ← forall_closedSet_alphaDiagThetaSplitTerm_iff]
  refine ⟨fun h ↦ ⟨fun t ht ↦ h t (mem_semiAbelianTermSetIII_iff.mpr (Or.inl (Or.inl ht))),
    fun k f i ↦ h _ (mem_semiAbelianTermSetIII_iff.mpr (Or.inl (Or.inr ⟨k, f, i, rfl⟩))),
    fun i ↦ h _ (mem_semiAbelianTermSetIII_iff.mpr (Or.inr ⟨i, rfl⟩))⟩,
    fun ⟨hS, hf, hdiag⟩ t ht ↦ ?_⟩
  rcases mem_semiAbelianTermSetIII_iff.mp ht with ((ht | ⟨_, f, i, rfl⟩) | ⟨i, rfl⟩)
  exacts [hS t ht, hf f i, hdiag i]

/-- Fourth semi-abelian ideal-determining term set replacing pure-ideal Ursini terms by
`subalgebraSplitTerms L`. -/
def semiAbelianTermSetIV (ut : L.UrsiniTerms) : Set L.SplitTerm :=
  subalgebraSplitTerms L ∪ Set.range (alphaDiagThetaSplitTerm ut) ∪
    {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity) (j : Fin k),
      t = alphaFunSingleThetaSplitTerm ut f i j}
theorem semiAbelianTermSetIV_def (ut : L.UrsiniTerms) :
    semiAbelianTermSetIV ut = (subalgebraSplitTerms L ∪ Set.range (alphaDiagThetaSplitTerm ut) ∪
      {t | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity) (j : Fin k),
        t = alphaFunSingleThetaSplitTerm ut f i j}) := by rfl
@[simp, grind =] theorem mem_semiAbelianTermSetIV_iff {ut : L.UrsiniTerms} {t : L.SplitTerm} :
    t ∈ semiAbelianTermSetIV ut ↔
      (t ∈ subalgebraSplitTerms L ∨ t ∈ Set.range (alphaDiagThetaSplitTerm ut)) ∨
      ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity) (j : Fin k),
        t = alphaFunSingleThetaSplitTerm ut f i j := by rfl
theorem isIdealTerm_of_mem_semiAbelianTermSetIV {V : L.Variety} {ut : L.UrsiniTerms}
    (hut : SatisfiesUrsiniTerms V ut) (hc : V.IsPointed ut.zero) {t : L.SplitTerm}
    (ht : t ∈ semiAbelianTermSetIV ut) : V.IsIdealTerm ut.zero t := by
  rcases mem_semiAbelianTermSetIV_iff.mp ht with ((ht | ⟨i, rfl⟩) | ⟨_, f, i, j, rfl⟩)
  exacts [isIdealTerm_of_mem_subalgebraSplitTerms hc ht,
    isIdealTerm_alphaDiagThetaSplitTerm hut i, isIdealTerm_alphaFunSingleThetaSplitTerm hut f i j]
theorem forall_mem_semiAbelianTermSetIV_closedSet_iff (ut : L.UrsiniTerms) (H : Set M) :
    (∀ t ∈ semiAbelianTermSetIV ut, t.ClosedSet H) ↔ Thm25SemiAbelianCondV ut H := by
  rw [thm25SemiAbelianCondV_iff, ← forall_mem_subalgebraSplitTerms_closedSet_iff,
    ← forall_closedSet_alphaDiagThetaSplitTerm_iff,
    ← forall_fun_closedSet_alphaFunSingleThetaSplitTerm_iff]
  refine ⟨fun h ↦ ⟨fun t ht ↦ h t (mem_semiAbelianTermSetIV_iff.mpr (Or.inl (Or.inl ht))),
    fun i ↦ h _ (mem_semiAbelianTermSetIV_iff.mpr (Or.inl (Or.inr ⟨i, rfl⟩))),
    fun k f i j ↦ h _ (mem_semiAbelianTermSetIV_iff.mpr (Or.inr ⟨k, f, i, j, rfl⟩))⟩,
    fun ⟨hS, hdiag, hsingle⟩ t ht ↦ ?_⟩
  rcases mem_semiAbelianTermSetIV_iff.mp ht with ((ht | ⟨i, rfl⟩) | ⟨_, f, i, j, rfl⟩)
  exacts [hS t ht, hdiag i, hsingle f i j]
end SplitTermConstructors

end Papers.arxiv_2103_01561
