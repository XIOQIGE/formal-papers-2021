module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07531.FirstOrderTheories

/-!
# Propositional Translation of Two-Sorted Terms (§5.1 of `arXiv:2105.07531`)

This module formalizes fresh-variable helpers, the propositional translations `transIndTerm` and
`transRingTerm` ($\langle t \rangle_\alpha$), degree bounds, and the §5.1 polynomial-family
representation lemma (`exists_ringTerm_transRingTerm_eq`).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_07531


open MvPolynomial

/-! ### 1. Fresh Variable Helpers -/

/-- Fresh index variable strictly greater than every element of `s`. -/
@[expose] def freshVarOfFinset (s : Finset ℕ) : ℕ :=
  s.sup (· + 1)

theorem freshVarOfFinset_notMem (s : Finset ℕ) : freshVarOfFinset s ∉ s := by
  intro hmem
  have hle : freshVarOfFinset s + 1 ≤ freshVarOfFinset s :=
    Finset.le_sup (f := (· + 1)) hmem
  omega

/-- Canonical fresh index variable not in `φ.freeIndVars`. -/
@[expose] def Formula.freshIndVar {R : Type*} (φ : Formula R) : ℕ :=
  freshVarOfFinset φ.freeIndVars

/-- Canonical fresh ring variable not in `φ.freeRingVars`. -/
@[expose] def Formula.freshRingVar {R : Type*} (φ : Formula R) : ℕ :=
  freshVarOfFinset φ.freeRingVars

theorem Formula.freshIndVar_notMem {R : Type*} (φ : Formula R) :
    φ.freshIndVar ∉ φ.freeIndVars :=
  freshVarOfFinset_notMem φ.freeIndVars

theorem Formula.freshRingVar_notMem {R : Type*} (φ : Formula R) :
    φ.freshRingVar ∉ φ.freeRingVars :=
  freshVarOfFinset_notMem φ.freeRingVars

/-! ### 2. Propositional Translation of Terms (§5.1 of `arXiv:2105.07531`) -/

/-- Propositional translation $\langle s \rangle_\alpha \in \mathbb{N}$ of an index-valued term `s`
(`sec:translate_terms`, `BA-SoS-full-version.tex:1917-1919`). -/
@[expose] def transIndTerm (α_ind : ℕ → ℕ) (s : IndTerm) : ℕ :=
  evalIndTerm α_ind s

/-- Lift a scalar assignment `α : Assignment R` to `MvPolynomial ℕ R` via `MvPolynomial.C`. -/
@[expose] noncomputable def Assignment.toMvPoly {R : Type*} [CommRing R] (α : Assignment R) :
    Assignment (MvPolynomial ℕ R) :=
  ⟨α.ind, fun y ↦ MvPolynomial.C (α.ring y)⟩

/-- Propositional translation of a `RingTerm R` under bound stacks `bi` and `br`. -/
@[expose] noncomputable def transRingTermAt {R : Type*} [CommRing R] (α : Assignment R)
    (bi : List ℕ) (br : List R) (t : RingTerm R) : MvPolynomial ℕ R :=
  evalAlgRingAt MvPolynomial.X α.toMvPoly bi (br.map MvPolynomial.C) t

/-- Propositional translation $\langle t \rangle_\alpha \in R[x_0, x_1, \dots]$ of a ring-valued
term `t` (`sec:translate_terms`, `BA-SoS-full-version.tex:1920-1942`). -/
@[expose]
noncomputable def transRingTerm {R : Type*} [CommRing R] (α : Assignment R) (t : RingTerm R) :
    MvPolynomial ℕ R :=
  evalAlgRing MvPolynomial.X α.toMvPoly t


/-- Characterization of `freshVarOfFinset` as `s.sup (· + 1)`. -/
theorem freshVarOfFinset_eq_sup (s : Finset ℕ) :
    freshVarOfFinset s = s.sup (· + 1) := rfl

/-- Structure characterization of `Assignment.toMvPoly`. -/
theorem Assignment.toMvPoly_eq_mk {R : Type*} [CommRing R] (α : Assignment R) :
    α.toMvPoly = ⟨α.ind, fun y ↦ MvPolynomial.C (α.ring y)⟩ := rfl

/-- Characterization of `transIndTerm` via `evalIndTerm`. -/
theorem transIndTerm_eq_evalIndTerm (α_ind : ℕ → ℕ) (s : IndTerm) :
    transIndTerm α_ind s = evalIndTerm α_ind s := rfl

/-- Characterization of `transRingTermAt` via `evalAlgRingAt`. -/
theorem transRingTermAt_eq_evalAlgRingAt {R : Type*} [CommRing R] (α : Assignment R)
    (bi : List ℕ) (br : List R) (t : RingTerm R) :
    transRingTermAt α bi br t =
      evalAlgRingAt MvPolynomial.X α.toMvPoly bi (br.map MvPolynomial.C) t := rfl

/-- Characterization of `transRingTerm` via `evalAlgRing`. -/
theorem transRingTerm_eq_evalAlgRing {R : Type*} [CommRing R] (α : Assignment R) (t : RingTerm R) :
    transRingTerm α t = evalAlgRing MvPolynomial.X α.toMvPoly t := rfl

/-- Evaluating $\langle t \rangle_\alpha$ at an oracle $A : \mathbb{N} \to R$ equals evaluating `t`
in the standard model $\langle \mathbb{N}, R, A \rangle$. -/
theorem eval_transRingTerm {R : Type*} [CommRing R] (A : ℕ → R) (α : Assignment R)
    (t : RingTerm R) :
    MvPolynomial.eval A (transRingTerm α t) = evalStdRing A α t := by
  have hgen : ∀ (bi : List ℕ) (br : List R) (w : RingTerm R),
      MvPolynomial.eval A (transRingTermAt α bi br w) = evalAlgRingAt A α bi br w := by
    intro bi br w
    induction w generalizing bi with
    | fvar _ => simp [transRingTermAt, evalAlgRingAt_fvar, Assignment.toMvPoly]
    | bvar k =>
      simp only [transRingTermAt, evalAlgRingAt_bvar, List.getElem?_map]
      cases br[k]? with
      | none => simp
      | some _ => simp
    | oracle _ => simp [transRingTermAt, evalAlgRingAt_oracle, Assignment.toMvPoly]
    | app _ _ _ => simp [transRingTermAt, evalAlgRingAt_app, Assignment.toMvPoly]
    | add t₁ t₂ ih₁ ih₂ =>
      change MvPolynomial.eval A (transRingTermAt α bi br t₁ + transRingTermAt α bi br t₂) =
        evalAlgRingAt A α bi br t₁ + evalAlgRingAt A α bi br t₂
      rw [map_add, ih₁ bi, ih₂ bi]
    | neg t ih =>
      change MvPolynomial.eval A (-transRingTermAt α bi br t) = -evalAlgRingAt A α bi br t
      rw [map_neg, ih bi]
    | mul t₁ t₂ ih₁ ih₂ =>
      change MvPolynomial.eval A (transRingTermAt α bi br t₁ * transRingTermAt α bi br t₂) =
        evalAlgRingAt A α bi br t₁ * evalAlgRingAt A α bi br t₂
      rw [map_mul, ih₁ bi, ih₂ bi]
    | bigSum _ _ _ ih =>
      simp only [transRingTermAt, evalAlgRingAt_bigSum, Assignment.toMvPoly, map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ ih (m :: bi)
  exact hgen [] [] t

/-- Uniform degree bound on $\langle t \rangle_\alpha$ independent of the assignment `α`
(`BA-SoS-full-version.tex:1920-1922`). -/
theorem totalDegree_transRingTerm_le {R : Type*} [CommRing R] (α : Assignment R)
    (t : RingTerm R) :
    (transRingTerm α t).totalDegree ≤ t.mulDeg := by
  have hgen : ∀ (bi : List ℕ) (br : List R) (w : RingTerm R),
      (transRingTermAt α bi br w).totalDegree ≤ w.mulDeg := by
    intro bi br w
    induction w generalizing bi with
    | fvar _ => simp [transRingTermAt, evalAlgRingAt_fvar, Assignment.toMvPoly,
      RingTerm.mulDeg_fvar]
    | bvar k =>
      simp only [transRingTermAt, evalAlgRingAt_bvar, List.getElem?_map, RingTerm.mulDeg_bvar]
      cases br[k]? <;> simp
    | oracle _ =>
      simp only [transRingTermAt, evalAlgRingAt_oracle, RingTerm.mulDeg_oracle]
      exact totalDegree_X_le _
    | app _ _ _ => simp [transRingTermAt, evalAlgRingAt_app, RingTerm.mulDeg_app]
    | add t₁ t₂ ih₁ ih₂ =>
      dsimp only [RingTerm.mulDeg_fvar, RingTerm.mulDeg_bvar, RingTerm.mulDeg_oracle,
        RingTerm.mulDeg_app, RingTerm.mulDeg_add, RingTerm.mulDeg_neg, RingTerm.mulDeg_mul,
        RingTerm.mulDeg_bigSum]
      exact (totalDegree_add (transRingTermAt α bi br t₁) (transRingTermAt α bi br t₂)).trans
        (max_le_max (ih₁ bi) (ih₂ bi))
    | neg t ih =>
      exact (totalDegree_neg (transRingTermAt α bi br t)).le.trans (ih bi)
    | mul t₁ t₂ ih₁ ih₂ =>
      exact (totalDegree_mul (transRingTermAt α bi br t₁) (transRingTermAt α bi br t₂)).trans
        (Nat.add_le_add (ih₁ bi) (ih₂ bi))
    | bigSum _ _ _ ih =>
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ ↦ ih (m :: bi))
  exact hgen [] [] t

private def prodOracleTerm {R : Type*} [CommRing R] {k : ℕ}
    (args_k1 : Fin (k + 1) → IndTerm) :
    (e : ℕ) → (Fin e → (Fin (k + 1) → ℕ) → ℕ) → RingTerm R
  | 0, _ => .one R
  | e' + 1, ν =>
    .mul (.oracle (.app (k + 1) (ν 0) args_k1))
      (prodOracleTerm args_k1 e' fun s ↦ ν s.succ)

private def sumHomTerm {R : Type*} (homTerm : ℕ → RingTerm R) : ℕ → RingTerm R
  | 0 => homTerm 0
  | n' + 1 => .add (sumHomTerm homTerm n') (homTerm (n' + 1))

/-- **§5.1 Lemma** (`BA-SoS-full-version.tex:1946-1953`): for any `d, k ∈ ℕ`, any family
$p_{n_1, \dots, n_k} \in R[x_0, x_1, \dots]$ of polynomials of total degree at most `d`, and any
`vars : Fin k → ℕ`, there exists a single locally closed ring term `t` (with free index variables
among `vars` and no free ring variables) such that
$\langle t \rangle_\alpha = p_{\alpha(i_1), \dots, \alpha(i_k)}$ for every assignment `α`. -/
theorem exists_ringTerm_transRingTerm_eq {R : Type*} [CommRing R] (d k : ℕ)
    (p : (Fin k → ℕ) → MvPolynomial ℕ R) (hp_deg : ∀ n_vec, (p n_vec).totalDegree ≤ d)
    (vars : Fin k → ℕ) :
    ∃ t : RingTerm R, t.IsLC ∧ t.freeRingVars = ∅ ∧
      (∀ v ∈ t.freeIndVars, ∃ r : Fin k, vars r = v) ∧
      ∀ α : Assignment R, transRingTerm α t = p (fun r ↦ α.ind (vars r)) := by
  classical
  have hmon_list : ∀ m : ℕ →₀ ℕ,
      ∃ vs : List ℕ, vs.length = m.degree ∧
        (vs.map (MvPolynomial.X : ℕ → MvPolynomial ℕ R)).prod = monomial m 1 := by
    intro m
    induction m using Finsupp.induction with
    | zero => exact ⟨[], by simp, by simp⟩
    | @single_add v r m _ _ ih =>
      obtain ⟨vs, hlen, hprod⟩ := ih
      refine ⟨List.replicate r v ++ vs, ?_, ?_⟩
      · simp [hlen, map_add, Finsupp.degree_single]
      · rw [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate, hprod,
        X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  let vs_of : (ℕ →₀ ℕ) → List ℕ := fun m ↦ (hmon_list m).choose
  have hvs_len : ∀ m, (vs_of m).length = m.degree := fun m ↦ (hmon_list m).choose_spec.1
  have hvs_prod : ∀ m, ((vs_of m).map (MvPolynomial.X : ℕ → MvPolynomial ℕ R)).prod =
      monomial m 1 := fun m ↦ (hmon_list m).choose_spec.2
  let s_hom (e : ℕ) (n_vec : Fin k → ℕ) : Finset (ℕ →₀ ℕ) :=
    (p n_vec).support.filter fun m ↦ m.degree = e
  let L_hom (e : ℕ) (n_vec : Fin k → ℕ) : List (ℕ →₀ ℕ) := (s_hom e n_vec).toList
  let args_k : Fin k → IndTerm := fun r ↦ .fvar (vars r)
  let args_k1 : Fin (k + 1) → IndTerm := Fin.snoc args_k (.bvar 0)
  have hargs_k_lc : ∀ r, (args_k r).IsLC := fun _ ↦ trivial
  have hargs_k1_lc : ∀ r, (args_k1 r).IsLCAt 1 := by
    intro r
    refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
    · simp [args_k1, IndTerm.isLCAt_bvar]
    · simp [args_k1, args_k, IndTerm.isLCAt_fvar]
  have hprod_lc : ∀ (e : ℕ) (ν : Fin e → (Fin (k + 1) → ℕ) → ℕ),
      (prodOracleTerm (R := R) args_k1 e ν).IsLCAt 1 0 := by
    intro e; induction e with
    | zero => intro _; exact RingTerm.const_isLCAt (1 : R) 1 0
    | succ _ ih => intro _; exact ⟨hargs_k1_lc, ih _⟩
  have hprod_fr : ∀ (e : ℕ) (ν : Fin e → (Fin (k + 1) → ℕ) → ℕ),
      (prodOracleTerm (R := R) args_k1 e ν).freeRingVars = ∅ := by
    intro e; induction e with
    | zero => intro _; rfl
    | succ _ ih => intro _; simp [prodOracleTerm, RingTerm.freeRingVars_oracle,
      RingTerm.freeRingVars_mul, ih]
  have hprod_fi : ∀ (e : ℕ) (ν : Fin e → (Fin (k + 1) → ℕ) → ℕ) (v : ℕ),
      v ∈ (prodOracleTerm (R := R) args_k1 e ν).freeIndVars → ∃ r : Fin k, vars r = v := by
    intro e; induction e with
    | zero =>
      intro _ _ hv
      simp [prodOracleTerm, RingTerm.one_eq_const, RingTerm.const_eq_app,
        RingTerm.freeIndVars_app] at hv
    | succ _ ih =>
      intro _ v hv
      rcases Finset.mem_union.mp hv with h₁ | h₂
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h₁
        revert hj
        refine Fin.lastCases ?_ (fun r₀ ↦ ?_) j
        · simp [args_k1, IndTerm.freeIndVars_bvar]
        · intro hj
          simp only [args_k1, Fin.snoc_castSucc, args_k, IndTerm.freeIndVars_fvar,
            Finset.mem_singleton] at hj
          exact ⟨r₀, hj.symm⟩
      · exact ih _ v h₂
  have hprod_eval : ∀ (α : Assignment R) (j : ℕ) (e : ℕ) (ν : Fin e → (Fin (k + 1) → ℕ) → ℕ),
      transRingTermAt α [j] [] (prodOracleTerm args_k1 e ν) =
        ((List.ofFn fun s : Fin e ↦
            ν s (Fin.snoc (fun r ↦ α.ind (vars r)) j)).map MvPolynomial.X).prod := by
    intro α j e
    have hargs_eval : (fun r ↦ evalIndTermAt α.ind [j] (args_k1 r)) =
        Fin.snoc (fun r ↦ α.ind (vars r)) j := by
      funext r
      refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
      · simp [args_k1, evalIndTermAt_bvar]
      · simp [args_k1, args_k, evalIndTermAt_fvar]
    induction e with
    | zero =>
      intro _
      simp [prodOracleTerm, transRingTermAt, evalAlgRingAt_app, RingTerm.one_eq_const,
        RingTerm.const_eq_app]
    | succ e' ih =>
      intro ν
      change MvPolynomial.X (ν 0 (fun r ↦ evalIndTermAt α.ind [j] (args_k1 r))) *
          transRingTermAt α [j] [] (prodOracleTerm args_k1 e' fun s ↦ ν s.succ) = _
      rw [hargs_eval, ih, List.ofFn_succ, List.map_cons, List.prod_cons]
  let ν_fn (e : ℕ) : Fin e → (Fin (k + 1) → ℕ) → ℕ := fun s w ↦
    let n_vec : Fin k → ℕ := fun r ↦ w r.castSucc
    let j : ℕ := w (Fin.last k)
    if hj : j < (L_hom e n_vec).length then ((vs_of ((L_hom e n_vec)[j]))[s.val]?).getD 0 else 0
  let homTerm (e : ℕ) : RingTerm R :=
    let N_fn : (Fin k → ℕ) → ℕ := fun n_vec ↦ (L_hom e n_vec).length
    let a_fn : (Fin (k + 1) → ℕ) → R := fun w ↦
      let n_vec : Fin k → ℕ := fun r ↦ w r.castSucc
      let j : ℕ := w (Fin.last k)
      if hj : j < (L_hom e n_vec).length then (p n_vec).coeff ((L_hom e n_vec)[j]) else 0
    .bigSum 0 (.app k N_fn args_k) (.mul (.app (k +
      1) a_fn args_k1) (prodOracleTerm args_k1 e (ν_fn e)))
  have hhom_eval : ∀ (α : Assignment R) (e : ℕ),
      transRingTerm α (homTerm e) =
        ∑ m ∈ s_hom e (fun r ↦ α.ind (vars r)),
          monomial m ((p (fun r ↦ α.ind (vars r))).coeff m) := by
    intro α e
    let n_vec : Fin k → ℕ := fun r ↦ α.ind (vars r)
    have hargs_k_ev : (fun r ↦ evalIndTermAt α.ind [] (args_k r)) = n_vec := rfl
    dsimp only [homTerm, transRingTerm, evalAlgRing_eq_at_nil, evalAlgRingAt_fvar,
      evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
      evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum, evalIndTermAt_fvar,
      evalIndTermAt_bvar, evalIndTermAt_app, Assignment.toMvPoly]
    rw [hargs_k_ev]
    let L := L_hom e n_vec
    refine Eq.trans ?_ ((s_hom e n_vec).sum_map_toList
      fun m ↦ monomial m ((p n_vec).coeff m))
    rw [← Fin.sum_univ_eq_sum_range]
    have hlist_fin : (L.map fun m ↦ monomial m ((p n_vec).coeff m)).sum =
        ∑ j : Fin L.length, monomial (L[j.val]) ((p n_vec).coeff (L[j.val])) := by
      conv_lhs => rw [← List.ofFn_getElem (xs := L)]
      rw [List.map_ofFn, Fin.sum_ofFn]
      rfl
    rw [hlist_fin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hargs_ev : ∀ r,
        evalIndTermAt α.ind [j.val] (args_k1 r) =
          Fin.snoc (α := fun _ ↦ ℕ) n_vec j.val r := by
      intro r
      refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
      · simp [args_k1, evalIndTermAt_bvar]
      · simp [args_k1, args_k, evalIndTermAt_fvar, n_vec]
    have hlt_L : j.val < (L_hom e n_vec).length := j.isLt
    simp only [hargs_ev, Fin.snoc_castSucc, Fin.snoc_last, hlt_L, ↓reduceDIte]
    have hpe := hprod_eval α j.val e (ν_fn e)
    simp only [transRingTermAt, List.map_nil, Assignment.toMvPoly, ν_fn] at hpe
    rw [hpe]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hm_mem : L[j.val] ∈ s_hom e n_vec :=
      Finset.mem_toList.mp (List.getElem_mem j.isLt)
    have hm_deg : (L[j.val]).degree = e := (Finset.mem_filter.mp hm_mem).2
    have hv_len : (vs_of (L[j.val])).length = e := (hvs_len _).trans hm_deg
    have hofFn_eq : (List.ofFn fun s : Fin e ↦
        if hj : j.val < (L_hom e (fun r ↦ α.ind (vars r))).length then
          ((vs_of ((L_hom e (fun r ↦ α.ind (vars r)))[j.val]))[s.val]?).getD 0
        else 0) = vs_of (L[j.val]) := by
      refine List.ext_getElem (by simp [hv_len]) fun idx _ h₂ ↦ ?_
      simp only [List.getElem_ofFn, L, n_vec, hlt_L, ↓reduceDIte]
      have h₂' : idx < (vs_of ((L_hom e (fun r ↦ α.ind (vars r)))[j.val])).length := h₂
      rw [List.getElem?_eq_getElem h₂']
      rfl
    rw [hofFn_eq, hvs_prod]
    simp [monomial_eq, L, n_vec]
  refine ⟨sumHomTerm homTerm d, ?_, ?_, ?_, ?_⟩
  · have hhom_lc : ∀ e, (homTerm e).IsLC := fun e ↦ ⟨hargs_k_lc, ⟨hargs_k1_lc, hprod_lc e _⟩⟩
    have hsum_lc : ∀ m_bound, (sumHomTerm homTerm m_bound).IsLC := by
      intro m_bound; induction m_bound with
      | zero => exact hhom_lc 0
      | succ n' ih => exact ⟨ih, hhom_lc (n' + 1)⟩
    exact hsum_lc d
  · have hhom_fr : ∀ e, (homTerm e).freeRingVars = ∅ := fun e ↦ by
      simp [homTerm, RingTerm.freeRingVars_app, RingTerm.freeRingVars_mul,
        RingTerm.freeRingVars_bigSum, hprod_fr]
    have hsum_fr : ∀ m_bound, (sumHomTerm homTerm m_bound).freeRingVars = ∅ := by
      intro m_bound; induction m_bound with
      | zero => exact hhom_fr 0
      | succ n' ih => simp [sumHomTerm, RingTerm.freeRingVars_add, ih, hhom_fr]
    exact hsum_fr d
  · have hhom_fi : ∀ e v, v ∈ (homTerm e).freeIndVars → ∃ r : Fin k, vars r = v := by
      intro e v hv
      rcases Finset.mem_union.mp hv with h₁ | h₂
      · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h₁
        simp only [args_k, IndTerm.freeIndVars_fvar, Finset.mem_singleton] at hr
        exact ⟨r, hr.symm⟩
      · rcases Finset.mem_union.mp h₂ with h₂a | h₂b
        · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h₂a
          revert hj
          refine Fin.lastCases ?_ (fun r₀ ↦ ?_) j
          · simp [args_k1, IndTerm.freeIndVars_bvar]
          · intro hj
            simp only [args_k1, Fin.snoc_castSucc, args_k, IndTerm.freeIndVars_fvar,
              Finset.mem_singleton] at hj
            exact ⟨r₀, hj.symm⟩
        · exact hprod_fi e _ v h₂b
    have hsum_fi : ∀ m_bound v,
        v ∈ (sumHomTerm homTerm m_bound).freeIndVars → ∃ r : Fin k, vars r = v := by
      intro m_bound; induction m_bound with
      | zero => exact hhom_fi 0
      | succ n' ih =>
        intro v hv
        rcases Finset.mem_union.mp hv with h₁ | h₂
        · exact ih v h₁
        · exact hhom_fi (n' + 1) v h₂
    exact hsum_fi d
  · intro α
    let n_vec : Fin k → ℕ := fun r ↦ α.ind (vars r)
    have hsum_ev : ∀ m_bound : ℕ, transRingTerm α (sumHomTerm homTerm m_bound) =
        ∑ e ∈ Finset.range (m_bound + 1),
          ∑ m ∈ s_hom e n_vec, monomial m ((p n_vec).coeff m) := by
      intro m_bound; induction m_bound with
      | zero =>
        dsimp only [sumHomTerm, Nat.zero_add]
        rw [Finset.sum_range_one]
        exact hhom_eval α 0
      | succ n' ih =>
        rw [Finset.sum_range_succ]
        change transRingTerm α (sumHomTerm homTerm n') + transRingTerm α (homTerm (n' + 1)) = _
        rw [ih, hhom_eval]
    rw [hsum_ev d]
    have hfib : (∑ e ∈ Finset.range (d + 1),
        ∑ m ∈ s_hom e n_vec, monomial m ((p n_vec).coeff m)) =
        ∑ m ∈ (p n_vec).support, monomial m ((p n_vec).coeff m) :=
      Finset.sum_fiberwise_of_maps_to
        (fun m hm ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((le_totalDegree hm).trans (hp_deg n_vec))))
        (fun m ↦ monomial m ((p n_vec).coeff m))
    rw [hfib, support_sum_monomial_coeff]

end Papers.arxiv_2105_07531
