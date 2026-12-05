module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Ugo Dal Lago, Paolo
   Pistone, "On Measure Quantifiers in First-Order Arithmetic (Long Version)", arXiv:2104.12124
   (v1), https://arxiv.org/abs/2104.12124. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12124.ArithmeticCoding
public import Papers.arxiv_2104_12124.OracleRecursion

/-!
# $\Delta_0$ Renaming, Bounded Quantifier Combinators, and Oracle Environments

This module provides the $\Delta_0$ renaming and bounded-quantifier infrastructure used by
`Arithmetization.lean` in the formalization of Section 4 (`Arit.tex`, lines 607–706) of
Antonelli, Dal Lago, and Pistone, *On Measure Quantifiers in First-Order Arithmetic (Long Version)*
(`arXiv:2104.12124v1`), under standard Lean axioms:

- **Set-level $\Delta_0$ semantics**: `evalFormula_delta0ExistsLe_mem_iff`,
  `evalFormula_delta0ForallLt_mem_iff`, and `mem_evalFormula_betaFormula_iff`.
- **Variable renaming (`renameTerm`, `renameFormula`)**: preserves `IsDelta0Formula` under
  injective renamings (`isDelta0Formula_renameFormula`), maps `freeVars`, and commutes with
  `evalFormula`.
- **Injective finite-prefix embeddings (`extendInj`)** and **oracle-evaluation environments
  (`oracleEnv`)**.
- **Bounded list conjunctions (`conjList`)** and **iterated bounded existential wrappers
  (`wrapExistsLeFrom`)**.

## Main declarations

- `Papers.arxiv_2104_12124.evalFormula_delta0ExistsLe_mem_iff`,
  `Papers.arxiv_2104_12124.evalFormula_delta0ForallLt_mem_iff`,
  `Papers.arxiv_2104_12124.mem_evalFormula_betaFormula_iff`: pointwise membership semantics for
  bounded $\Delta_0$ quantifiers and `betaFormula`.
- `Papers.arxiv_2104_12124.renameTerm`, `Papers.arxiv_2104_12124.renameFormula`,
  `Papers.arxiv_2104_12124.isDelta0Formula_renameFormula`,
  `Papers.arxiv_2104_12124.freeVars_renameFormula`,
  `Papers.arxiv_2104_12124.evalFormula_renameFormula`: injective variable renaming on `MQPA`.
- `Papers.arxiv_2104_12124.extendInj`, `Papers.arxiv_2104_12124.oracleEnv`,
  `Papers.arxiv_2104_12124.conjList`, `Papers.arxiv_2104_12124.wrapExistsLeFrom`: finite
  target embedding, oracle environment, and bounded conjunction/quantifier combinators.

## Source correspondence

Supports the inductive arithmetization proof of Lemma 4 (``,
`Arit.tex`, lines 607–706, `arXiv:2104.12124v1`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_12124

section Delta0Membership

/-- Pointwise membership characterization of `delta0ExistsLe x w t F` in `evalFormula`. -/
lemma evalFormula_delta0ExistsLe_mem_iff {ξ : Env} {x w : ℕ} {t : Term} {F : Formula}
    (hxw : x ≠ w) (hxt : x ∉ freeVarsTerm t) (hwt : w ∉ freeVarsTerm t)
    {ω : CantorSpace} :
    ω ∈ evalFormula ξ (delta0ExistsLe x w t F) ↔
      ∃ vx ≤ evalTerm ξ t, ω ∈ evalFormula (envUpdate ξ x vx) F := by
  rw [delta0ExistsLe_def]
  simp only [evalFormula_exists, evalFormula_and, evalFormula_eq,
    Set.mem_iUnion, Set.mem_inter_iff]
  refine exists_congr fun vx ↦ and_congr_left fun _ ↦ ?_
  refine ⟨fun ⟨vw, hvw⟩ ↦ ?_, fun hle ↦ ⟨evalTerm ξ t - vx, ?_⟩⟩
  · have ht_eq : evalTerm (envUpdate (envUpdate ξ x vx) w vw) t = evalTerm ξ t :=
      evalTerm_congr_env fun z hz ↦ by
        simp [show z ≠ w by rintro rfl; exact hwt hz, show z ≠ x by rintro rfl; exact hxt hz]
    split_ifs at hvw with heq
    · rw [evalTerm_add, evalTerm_var, evalTerm_var, ht_eq, envUpdate_same,
        envUpdate_of_ne _ _ hxw, envUpdate_same] at heq
      omega
    · cases hvw
  · have ht_eq :
        evalTerm (envUpdate (envUpdate ξ x vx) w (evalTerm ξ t - vx)) t = evalTerm ξ t :=
      evalTerm_congr_env fun z hz ↦ by
        simp [show z ≠ w by rintro rfl; exact hwt hz, show z ≠ x by rintro rfl; exact hxt hz]
    have heq : evalTerm (envUpdate (envUpdate ξ x vx) w (evalTerm ξ t - vx))
        (.add (.var x) (.var w)) =
        evalTerm (envUpdate (envUpdate ξ x vx) w (evalTerm ξ t - vx)) t := by
      rw [evalTerm_add, evalTerm_var, evalTerm_var, ht_eq, envUpdate_same,
        envUpdate_of_ne _ _ hxw, envUpdate_same]
      omega
    simp [heq]

/-- Pointwise membership characterization of `delta0ForallLt x w t F` in `evalFormula`. -/
lemma evalFormula_delta0ForallLt_mem_iff {ξ : Env} {x w : ℕ} {t : Term} {F : Formula}
    (hxw : x ≠ w) (hxt : x ∉ freeVarsTerm t) (hwt : w ∉ freeVarsTerm t)
    {ω : CantorSpace} :
    ω ∈ evalFormula ξ (delta0ForallLt x w t F) ↔
      ∀ vx < evalTerm ξ t, ω ∈ evalFormula (envUpdate ξ x vx) F := by
  rw [delta0ForallLt_def]
  simp only [evalFormula_forall, evalFormula_or, evalFormula_neg,
    evalFormula_exists, evalFormula_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
    Set.mem_iUnion]
  refine forall_congr' fun vx ↦ ?_
  have hlt : (∃ vw : ℕ, ω ∈ if evalTerm (envUpdate (envUpdate ξ x vx) w vw)
      (.add (.var x) (.succ (.var w))) =
      evalTerm (envUpdate (envUpdate ξ x vx) w vw) t then Set.univ else ∅) ↔
      vx < evalTerm ξ t := by
    refine ⟨fun ⟨vw, hvw⟩ ↦ ?_, fun hlt ↦ ⟨evalTerm ξ t - vx - 1, ?_⟩⟩
    · have ht_eq : evalTerm (envUpdate (envUpdate ξ x vx) w vw) t = evalTerm ξ t :=
        evalTerm_congr_env fun z hz ↦ by
          simp [show z ≠ w by rintro rfl; exact hwt hz, show z ≠ x by rintro rfl; exact hxt hz]
      split_ifs at hvw with heq
      · rw [evalTerm_add, evalTerm_succ, evalTerm_var, evalTerm_var, ht_eq, envUpdate_same,
          envUpdate_of_ne _ _ hxw, envUpdate_same] at heq
        omega
      · cases hvw
    · have ht_eq :
          evalTerm (envUpdate (envUpdate ξ x vx) w (evalTerm ξ t - vx - 1)) t = evalTerm ξ t :=
        evalTerm_congr_env fun z hz ↦ by
          simp [show z ≠ w by rintro rfl; exact hwt hz, show z ≠ x by rintro rfl; exact hxt hz]
      have heq : evalTerm (envUpdate (envUpdate ξ x vx) w (evalTerm ξ t - vx - 1))
          (.add (.var x) (.succ (.var w))) =
          evalTerm (envUpdate (envUpdate ξ x vx) w (evalTerm ξ t - vx - 1)) t := by
        rw [evalTerm_add, evalTerm_succ, evalTerm_var, evalTerm_var, ht_eq, envUpdate_same,
          envUpdate_of_ne _ _ hxw, envUpdate_same]
        omega
      simp [heq]
  rw [hlt, imp_iff_not_or]

/-- Pointwise membership characterization of `betaFormula c i r` in `evalFormula`. -/
lemma mem_evalFormula_betaFormula_iff {ξ : Env} {c i r : Term} {ω : CantorSpace} :
    ω ∈ evalFormula ξ (betaFormula c i r) ↔
      Nat.beta (evalTerm ξ c) (evalTerm ξ i) = evalTerm ξ r := by
  rw [evalFormula_betaFormula]
  split_ifs with h <;> simp [h]

end Delta0Membership

section Renaming

/-- Rename all ground variables in a `Term` according to `σ : ℕ → ℕ`. -/
def renameTerm (σ : ℕ → ℕ) : Term → Term
  | .var x => .var (σ x)
  | .zero => .zero
  | .succ t => .succ (renameTerm σ t)
  | .add t s => .add (renameTerm σ t) (renameTerm σ s)
  | .mul t s => .mul (renameTerm σ t) (renameTerm σ s)

@[simp] lemma renameTerm_var (σ : ℕ → ℕ) (x : ℕ) : renameTerm σ (.var x) = .var (σ x) := by rfl
@[simp] lemma renameTerm_zero (σ : ℕ → ℕ) : renameTerm σ .zero = .zero := by rfl
@[simp] lemma renameTerm_succ (σ : ℕ → ℕ) (t : Term) :
    renameTerm σ (.succ t) = .succ (renameTerm σ t) := by rfl
@[simp] lemma renameTerm_add (σ : ℕ → ℕ) (t s : Term) :
    renameTerm σ (.add t s) = .add (renameTerm σ t) (renameTerm σ s) := by rfl
@[simp] lemma renameTerm_mul (σ : ℕ → ℕ) (t s : Term) :
    renameTerm σ (.mul t s) = .mul (renameTerm σ t) (renameTerm σ s) := by rfl

/-- Term evaluation commutes with variable renaming via environment precomposition. -/
lemma evalTerm_renameTerm (ξ : Env) (σ : ℕ → ℕ) (t : Term) :
    evalTerm ξ (renameTerm σ t) = evalTerm (ξ ∘ σ) t := by
  induction t <;> simp [renameTerm, *]

/-- Free variables of a renamed `Term` equal the image of its free variables under `σ`. -/
lemma freeVarsTerm_renameTerm (σ : ℕ → ℕ) (t : Term) :
    freeVarsTerm (renameTerm σ t) = (freeVarsTerm t).image σ := by
  induction t with
  | var _ | zero => simp [renameTerm]
  | succ _ ih => simpa [renameTerm] using ih
  | add _ _ iht ihs | mul _ _ iht ihs =>
    simp [renameTerm, iht, ihs, Finset.image_union]

/-- Rename all variables (free and bound) in a `Formula` according to `σ : ℕ → ℕ`. -/
def renameFormula (σ : ℕ → ℕ) : Formula → Formula
  | .flip t => .flip (renameTerm σ t)
  | .eq t s => .eq (renameTerm σ t) (renameTerm σ s)
  | .neg F => .neg (renameFormula σ F)
  | .or F G => .or (renameFormula σ F) (renameFormula σ G)
  | .and F G => .and (renameFormula σ F) (renameFormula σ G)
  | .exists x F => .exists (σ x) (renameFormula σ F)
  | .forall x F => .forall (σ x) (renameFormula σ F)
  | .box t s F => .box (renameTerm σ t) (renameTerm σ s) (renameFormula σ F)
  | .dia t s F => .dia (renameTerm σ t) (renameTerm σ s) (renameFormula σ F)

/-- Injective variable renaming preserves `IsDelta0Formula`. -/
lemma isDelta0Formula_renameFormula {σ : ℕ → ℕ} (hσ : Function.Injective σ)
    {F : Formula} (hF : IsDelta0Formula F) :
    IsDelta0Formula (renameFormula σ F) := by
  have hnotmem : ∀ {z : ℕ} {t : Term}, z ∉ freeVarsTerm t →
    σ z ∉ freeVarsTerm (renameTerm σ t) := by
    intro z t hzt hz
    rw [freeVarsTerm_renameTerm, Finset.mem_image] at hz
    obtain ⟨u, hut, hu⟩ := hz
    exact hzt (hσ hu ▸ hut)
  induction hF with
  | flip t => exact .flip (renameTerm σ t)
  | eq t s => exact .eq (renameTerm σ t) (renameTerm σ s)
  | neg _ ih => exact .neg ih
  | or _ _ ihF ihG => exact .or ihF ihG
  | and _ _ ihF ihG => exact .and ihF ihG
  | existsLe x w t hxw hxt hwt _ ih =>
    exact .existsLe (σ x) (σ w) (renameTerm σ t) (hσ.ne hxw) (hnotmem hxt) (hnotmem hwt) ih
  | existsLt x w t hxw hxt hwt _ ih =>
    exact .existsLt (σ x) (σ w) (renameTerm σ t) (hσ.ne hxw) (hnotmem hxt) (hnotmem hwt) ih
  | forallLe x w t hxw hxt hwt _ ih =>
    exact .forallLe (σ x) (σ w) (renameTerm σ t) (hσ.ne hxw) (hnotmem hxt) (hnotmem hwt) ih
  | forallLt x w t hxw hxt hwt _ ih =>
    exact .forallLt (σ x) (σ w) (renameTerm σ t) (hσ.ne hxw) (hnotmem hxt) (hnotmem hwt) ih

/-- Under an injective renaming `σ`, `freeVars (renameFormula σ F) = (freeVars F).image σ`. -/
lemma freeVars_renameFormula {σ : ℕ → ℕ} (hσ : Function.Injective σ) (F : Formula) :
    freeVars (renameFormula σ F) = (freeVars F).image σ := by
  induction F with
  | flip t =>
    simp [renameFormula, freeVarsTerm_renameTerm]
  | eq t s =>
    simp [renameFormula, freeVarsTerm_renameTerm, Finset.image_union]
  | neg _ ih =>
    simp [renameFormula, ih]
  | or _ _ ihF ihG | and _ _ ihF ihG =>
    simp [renameFormula, ihF, ihG, Finset.image_union]
  | «exists» x _ ih | «forall» x _ ih =>
    simp only [renameFormula, freeVars_exists, freeVars_forall, ih]
    ext v
    simp only [Finset.mem_erase, Finset.mem_image]
    refine ⟨fun ⟨hne, u, hu, huv⟩ ↦ ⟨u, ⟨fun hux ↦ hne (huv ▸ hux ▸ rfl), hu⟩, huv⟩,
      fun ⟨u, ⟨hux, hu⟩, huv⟩ ↦ ⟨fun hvx ↦ hux (hσ (huv.trans hvx)), u, hu, huv⟩⟩
  | box t s _ ih | dia t s _ ih =>
    simp [renameFormula, freeVarsTerm_renameTerm, ih, Finset.image_union]

private lemma comp_envUpdate_of_injective {ξ : Env} {σ : ℕ → ℕ}
    (hσ : Function.Injective σ) (x i : ℕ) :
    (envUpdate ξ (σ x) i) ∘ σ = envUpdate (ξ ∘ σ) x i := by
  funext y
  by_cases hy : y = x
  · subst hy; simp
  · simp [Function.comp_apply, envUpdate_of_ne, hσ.ne hy, hy]

/-- Under an injective renaming `σ`, `evalFormula ξ (renameFormula σ F) = evalFormula (ξ ∘ σ) F`. -/
lemma evalFormula_renameFormula {σ : ℕ → ℕ} (hσ : Function.Injective σ)
    (ξ : Env) (F : Formula) :
    evalFormula ξ (renameFormula σ F) = evalFormula (ξ ∘ σ) F := by
  induction F generalizing ξ with
  | flip t => simp [renameFormula, evalTerm_renameTerm]
  | eq t s => simp [renameFormula, evalTerm_renameTerm]
  | neg _ ih => simp [renameFormula, ih]
  | or _ _ ihF ihG => simp [renameFormula, ihF, ihG]
  | and _ _ ihF ihG => simp [renameFormula, ihF, ihG]
  | «exists» x _ ih =>
    simp only [renameFormula, evalFormula_exists]
    exact Set.iUnion_congr fun i ↦ by rw [ih, comp_envUpdate_of_injective hσ]
  | «forall» x _ ih =>
    simp only [renameFormula, evalFormula_forall]
    exact Set.iInter_congr fun i ↦ by rw [ih, comp_envUpdate_of_injective hσ]
  | box t s _ ih =>
    simp [renameFormula, evalFormula_box, evalTerm_renameTerm, ih]
  | dia t s _ ih =>
    simp [renameFormula, evalFormula_dia, evalTerm_renameTerm, ih]

/-- Extend an embedding `targets : Fin k → ℕ` bounded by `M` to a total injection `ℕ → ℕ`. -/
def extendInj {k : ℕ} (targets : Fin k → ℕ) (M : ℕ) (v : ℕ) : ℕ :=
  if hv : v < k then targets ⟨v, hv⟩ else M + v

@[simp] lemma extendInj_of_lt {k : ℕ} (targets : Fin k → ℕ) (M : ℕ) {v : ℕ} (hv : v < k) :
    extendInj targets M v = targets ⟨v, hv⟩ := by
  simp [extendInj, hv]

lemma extendInj_injective {k : ℕ} {targets : Fin k → ℕ} {M : ℕ}
    (ht : Function.Injective targets) (hbound : ∀ i : Fin k, targets i < M) :
    Function.Injective (extendInj targets M) := by
  intro v₁ v₂ heq
  dsimp only [extendInj] at heq
  split_ifs at heq with h₁ h₂ h₂
  · exact congrArg Fin.val (ht heq)
  · have := hbound ⟨v₁, h₁⟩; omega
  · have := hbound ⟨v₂, h₂⟩; omega
  · omega

lemma freeVars_rename_extendInj_subset {k : ℕ} {targets : Fin k → ℕ} {M : ℕ}
    (ht : Function.Injective targets) (hbound : ∀ i : Fin k, targets i < M)
    {G : Formula} (hfree : freeVars G ⊆ Finset.range k) :
    freeVars (renameFormula (extendInj targets M) G) ⊆
      (Finset.univ : Finset (Fin k)).image targets := by
  rw [freeVars_renameFormula (extendInj_injective ht hbound)]
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  have huk : u < k := Finset.mem_range.mp (hfree hu)
  refine Finset.mem_image.mpr ⟨⟨u, huk⟩, Finset.mem_univ _, ?_⟩
  simp [extendInj, huk]

lemma evalFormula_rename_extendInj {k : ℕ} {targets : Fin k → ℕ} {M : ℕ}
    (ht : Function.Injective targets) (hbound : ∀ i : Fin k, targets i < M)
    {G : Formula} (hfree : freeVars G ⊆ Finset.range k)
    {ξ η : Env} (hmatch : ∀ i : Fin k, η i.1 = ξ (targets i)) :
    evalFormula ξ (renameFormula (extendInj targets M) G) = evalFormula η G := by
  rw [evalFormula_renameFormula (extendInj_injective ht hbound)]
  refine evalFormula_congr_env fun v hv ↦ ?_
  have hvk : v < k := Finset.mem_range.mp (hfree hv)
  simp [Function.comp_apply, extendInj, hvk, hmatch ⟨v, hvk⟩]

end Renaming

section OracleEnvironmentAndCombinators

/-- Canonical environment placing `ns` in variables `0 .. m - 1`, output `l` in `m`, and global
bound `B` in `m + 1`. -/
def oracleEnv {m : ℕ} (ns : List.Vector ℕ m) (l B : ℕ) : Env :=
  fun v ↦ if hv : v < m then ns.get ⟨v, hv⟩ else if v = m then l else if v = m + 1 then B else 0

lemma oracleEnv_def {m : ℕ} (ns : List.Vector ℕ m) (l B : ℕ) :
    oracleEnv ns l B =
      fun v ↦ if hv : v < m then ns.get ⟨v, hv⟩
        else if v = m then l else if v = m + 1 then B else 0 := by rfl

@[simp] lemma oracleEnv_lt {m : ℕ} (ns : List.Vector ℕ m) (l B : ℕ) (i : Fin m) :
    oracleEnv ns l B i.1 = ns.get i := by
  simp [oracleEnv, i.2]

@[simp] lemma oracleEnv_m {m : ℕ} (ns : List.Vector ℕ m) (l B : ℕ) :
    oracleEnv ns l B m = l := by
  simp [oracleEnv]

@[simp] lemma oracleEnv_succ_m {m : ℕ} (ns : List.Vector ℕ m) (l B : ℕ) :
    oracleEnv ns l B (m + 1) = B := by
  simp [oracleEnv]

/-- Conjunction of a list of `Formula`s (`0 = 0` for the empty list). -/
def conjList : List Formula → Formula
  | [] => Formula.top
  | [F] => F
  | F :: Fs => .and F (conjList Fs)

lemma isDelta0Formula_conjList {Fs : List Formula}
    (hFs : ∀ F ∈ Fs, IsDelta0Formula F) : IsDelta0Formula (conjList Fs) := by
  induction Fs with
  | nil => rw [conjList, Formula.top_def]; exact .eq .zero .zero
  | cons F Fs ih =>
    cases Fs with
    | nil => exact hFs F (by simp)
    | cons F' Fs' =>
      exact .and (hFs F (by simp)) (ih fun G hG ↦ hFs G (by simp [hG]))

lemma freeVars_conjList_subset {Fs : List Formula} {S : Finset ℕ}
    (hFs : ∀ F ∈ Fs, freeVars F ⊆ S) : freeVars (conjList Fs) ⊆ S := by
  induction Fs with
  | nil => simp [conjList]
  | cons F Fs ih =>
    cases Fs with
    | nil => exact hFs F (by simp)
    | cons F' Fs' =>
      intro v hv
      simp only [conjList, freeVars_and, Finset.mem_union] at hv
      rcases hv with hvF | hvRest
      · exact hFs F (by simp) hvF
      · exact ih (fun G hG ↦ hFs G (by simp [hG])) hvRest

@[simp] lemma mem_evalFormula_conjList_iff {ξ : Env} {Fs : List Formula} {ω : CantorSpace} :
    ω ∈ evalFormula ξ (conjList Fs) ↔ ∀ F ∈ Fs, ω ∈ evalFormula ξ F := by
  induction Fs with
  | nil => simp [conjList]
  | cons F Fs ih =>
    cases Fs with
    | nil => simp [conjList]
    | cons F' Fs' =>
      simp only [conjList, evalFormula_and, Set.mem_inter_iff, ih, List.mem_cons, forall_eq_or_imp]

/-- Wrap `F` with `k` bounded existential quantifiers `∃ v ≤ t` for variables
`start, start + 1, ..., start + k - 1`, using witness variable `w`. -/
def wrapExistsLeFrom (start w : ℕ) (t : Term) : ℕ → Formula → Formula
  | 0, F => F
  | k + 1, F => delta0ExistsLe (start + k) w t (wrapExistsLeFrom start w t k F)

lemma isDelta0Formula_wrapExistsLeFrom {start w : ℕ} {t : Term} (k : ℕ) {F : Formula}
    (hw : start + k ≤ w) (hxt : ∀ i < k, start + i ∉ freeVarsTerm t)
    (hwt : w ∉ freeVarsTerm t) (hF : IsDelta0Formula F) :
    IsDelta0Formula (wrapExistsLeFrom start w t k F) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    exact isDelta0Formula_delta0ExistsLe t (by omega) (hxt k (Nat.lt_succ_self k)) hwt
      (ih (by omega) fun i hi ↦ hxt i (Nat.lt_succ_of_lt hi))

lemma freeVars_wrapExistsLeFrom_subset (start w : ℕ) (t : Term) (k : ℕ) (F : Formula) :
    freeVars (wrapExistsLeFrom start w t k F) ⊆
      freeVarsTerm t ∪ (freeVars F).filter (fun v ↦ ¬ (start ≤ v ∧ v < start + k)) := by
  induction k with
  | zero =>
    intro v hv
    simp only [Finset.mem_union, Finset.mem_filter]
    exact Or.inr ⟨hv, by omega⟩
  | succ k ih =>
    intro v hv
    have hv' := freeVars_delta0ExistsLe_subset _ _ _ _ hv
    simp only [Finset.mem_erase, Finset.mem_union] at hv'
    rcases hv' with ⟨hne, hvt | hrest⟩
    · exact Finset.mem_union_left _ hvt
    · have hv'' := ih hrest
      simp only [Finset.mem_union, Finset.mem_filter] at hv'' ⊢
      rcases hv'' with hvt | ⟨hvF, hnot⟩
      · exact Or.inl hvt
      · exact Or.inr ⟨hvF, by omega⟩

lemma evalFormula_wrapExistsLeFrom_mem_iff {start w : ℕ} {t : Term} (k : ℕ)
    {F : Formula} (hw : start + k ≤ w) (hwt : w ∉ freeVarsTerm t)
    (ht : ∀ j < k, start + j ∉ freeVarsTerm t) (ξ : Env) (ω : CantorSpace) :
    ω ∈ evalFormula ξ (wrapExistsLeFrom start w t k F) ↔
      ∃ vs : Fin k → ℕ, (∀ i : Fin k, vs i ≤ evalTerm ξ t) ∧
        ω ∈ evalFormula
          (fun v ↦ if hv : start ≤ v ∧ v < start + k then vs ⟨v - start, by omega⟩ else ξ v)
          F := by
  induction k generalizing ξ with
  | zero =>
    simp only [wrapExistsLeFrom]
    refine ⟨fun h ↦ ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩, fun ⟨_, _, h⟩ ↦ ?_⟩
    · simpa [show ∀ v, ¬ (start ≤ v ∧ v < start) from fun v ↦ by omega] using h
    · simpa [show ∀ v, ¬ (start ≤ v ∧ v < start) from fun v ↦ by omega] using h
  | succ k ih =>
    rw [wrapExistsLeFrom,
      evalFormula_delta0ExistsLe_mem_iff (by omega) (ht k (Nat.lt_succ_self k)) hwt]
    have hcongr : ∀ vx : ℕ,
        evalTerm (envUpdate ξ (start + k) vx) t = evalTerm ξ t := fun vx ↦
      evalTerm_congr_env fun z hz ↦ by
        simp [show z ≠ start + k by rintro rfl; exact ht k (Nat.lt_succ_self k) hz]
    refine ⟨fun ⟨vk, hvk, hrest⟩ ↦ ?_, fun ⟨vs, hvs, hF⟩ ↦ ?_⟩
    · obtain ⟨vs, hvs, hF⟩ :=
        (ih (by omega) (fun j hj ↦ ht j (Nat.lt_succ_of_lt hj))
          (envUpdate ξ (start + k) vk)).mp hrest
      refine ⟨Fin.snoc vs vk, fun i ↦ Fin.lastCases (by simpa using hvk)
        (fun j ↦ by simpa [hcongr vk] using hvs j) i, ?_⟩
      rwa [← evalFormula_congr_env (F := F) fun v _ ↦ ?_]
      by_cases hv : start ≤ v ∧ v < start + k
      · have hne : v ≠ start + k := by omega
        have hv' : start ≤ v ∧ v < start + (k + 1) := by omega
        simp only [hv, hv']
        exact (Fin.snoc_castSucc (α := fun _ ↦ ℕ) vk vs
          ⟨v - start, Nat.sub_lt_left_of_lt_add hv.1 hv.2⟩).symm
      · by_cases hvk_eq : v = start + k
        · subst hvk_eq
          simp [envUpdate_same, Fin.snoc]
        · have hv' : ¬ (start ≤ v ∧ v < start + (k + 1)) := by omega
          simp [hv, hv', hvk_eq]
    · refine ⟨vs (Fin.last k), hvs (Fin.last k), ?_⟩
      refine (ih (by omega) (fun j hj ↦ ht j (Nat.lt_succ_of_lt hj))
        (envUpdate ξ (start + k) (vs (Fin.last k)))).mpr
        ⟨fun j ↦ vs j.castSucc, fun j ↦ by simpa [hcongr _] using hvs j.castSucc, ?_⟩
      rwa [← evalFormula_congr_env (F := F) fun v _ ↦ ?_]
      by_cases hv : start ≤ v ∧ v < start + k
      · have hv' : start ≤ v ∧ v < start + (k + 1) := by omega
        simp [hv, hv', Fin.castSucc]
      · by_cases hvk_eq : v = start + k
        · subst hvk_eq
          have hv' : start ≤ start + k ∧ start + k < start + (k + 1) := by omega
          simp [hv', Fin.last]
        · have hv' : ¬ (start ≤ v ∧ v < start + (k + 1)) := by omega
          simp [hv, hv', hvk_eq]

end OracleEnvironmentAndCombinators

end Papers.arxiv_2104_12124
