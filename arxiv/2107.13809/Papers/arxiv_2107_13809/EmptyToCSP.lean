module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Barsukov, Mamadou Moustapha Kanté,
   "Generalisations of Matrix Partitions : Complexity and Obstructions", arXiv:2107.13809,
   https://arxiv.org/abs/2107.13809, DOI: https://doi.org/10.1016/j.tcs.2024.114652. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13809.Defs

/-!
# Equivalence of `MP_∅^σ` with `CSP^{σ_CSP}` and Uniqueness of Cores (Section 3)

This module formalizes Section 3 (`mpartition_arxiv.tex:234-295`) of Barsukov and Kanté
(`arXiv:2107.13809`): the doubled signature `cspSig σ`, the mutually inverse polynomial-time
translations `toCSP` and `ofCSP`, Observation 3.1 (`obs_mptocsp_ptime`), Observation 3.2
(`obs_mptocsp_equiv`), Theorem 3.3 (`thm_mptocsp`), dichotomy transfer
(`hasPNPDichotomy_mpEmpty_iff_csp`), and Proposition 3.4 (`prop_exists_unique_core_01`,
`prop_exists_unique_core_star`, `prop_exists_unique_core_empty`).
-/

public section

namespace Papers.arxiv_2107_13809

open PaperLib Function Turing.MultiTapeTM Cslib.Complexity

/-- Doubled signature `σ_CSP = {R_{0,0}, R_{0,1}, ..., R_{p-1,0}, R_{p-1,1}}` associated to `σ`
(`mpartition_arxiv.tex:242-244`). -/
@[expose] def cspSig (σ : FinSignature) : FinSignature where
  numRels := 2 * σ.numRels
  arity j := σ.arity ⟨j.1 / 2, by omega⟩

@[simp] theorem cspSig_numRels (σ : FinSignature) : (cspSig σ).numRels = 2 * σ.numRels := rfl

@[simp] theorem cspSig_arity (σ : FinSignature) (j : Fin (cspSig σ).numRels) :
    (cspSig σ).arity j = σ.arity ⟨j.1 / 2, by have := j.2; dsimp [cspSig] at this; omega⟩ := rfl

/-- Symbol index `R_{i, 0}` (`2 * i`) in `cspSig σ`. -/
@[expose] def cspSym0 {σ : FinSignature} (i : Fin σ.numRels) : Fin (cspSig σ).numRels :=
  ⟨2 * i.1, by change 2 * i.1 < 2 * σ.numRels; omega⟩

/-- Symbol index `R_{i, 1}` (`2 * i + 1`) in `cspSig σ`. -/
@[expose] def cspSym1 {σ : FinSignature} (i : Fin σ.numRels) : Fin (cspSig σ).numRels :=
  ⟨2 * i.1 + 1, by change 2 * i.1 + 1 < 2 * σ.numRels; omega⟩

theorem cspSig_arity_sym0 {σ : FinSignature} (i : Fin σ.numRels) :
    (cspSig σ).arity (cspSym0 i) = σ.arity i := by
  change σ.arity ⟨2 * i.1 / 2, _⟩ = σ.arity i
  congr 1; apply Fin.ext; dsimp; omega

theorem cspSig_arity_sym1 {σ : FinSignature} (i : Fin σ.numRels) :
    (cspSig σ).arity (cspSym1 i) = σ.arity i := by
  change σ.arity ⟨(2 * i.1 + 1) / 2, _⟩ = σ.arity i
  congr 1; apply Fin.ext; dsimp; omega

private theorem interp_cast_eq {σ : FinSignature} {P V : Type*}
    (s : RelStruct σ.arity P V) {i₁ i₂ : Fin σ.numRels} (hi : i₁ = i₂)
    (ha : σ.arity i₁ = σ.arity i₂) (t : Fin (σ.arity i₂) → V) :
    s.interp i₁ (t ∘ Fin.cast ha) = s.interp i₂ t := by
  subst hi; rfl

/-- Convert a `(∅, σ)`-structure `A_∅` into its corresponding Boolean relational `σ_CSP`-structure
`A_CSP` via `eq:emptysetcsp_equation` (`mpartition_arxiv.tex:246-249`). -/
@[expose] def toCSP {σ : FinSignature} (A : FinRelStruct σ PosetEmpty) :
    FinRelStruct (cspSig σ) Bool where
  numVerts := A.numVerts
  struct :=
    { interp := fun j t ↦
        let p := (A.struct.interp
          ⟨j.1 / 2, by have hj : j.1 < 2 * σ.numRels := j.2; omega⟩ t).toBoolPair
        if j.1 % 2 = 0 then p.1 else p.2 }

@[simp] theorem toCSP_numVerts {σ : FinSignature} (A : FinRelStruct σ PosetEmpty) :
    (toCSP A).numVerts = A.numVerts := rfl

@[simp] theorem toCSP_interp {σ : FinSignature} (A : FinRelStruct σ PosetEmpty)
    (j : Fin (cspSig σ).numRels) (t : Fin ((cspSig σ).arity j) → Fin A.numVerts) :
    (toCSP A).struct.interp j t =
      let i : Fin σ.numRels := ⟨j.1 / 2, by have hj : j.1 < 2 * σ.numRels := j.2; omega⟩
      if j.1 % 2 = 0 then (A.struct.interp i t).toBoolPair.1
      else (A.struct.interp i t).toBoolPair.2 :=
  rfl

/-- Inverse of `toCSP`, reconstructing a `(∅, σ)`-structure `A_∅` from a Boolean `σ_CSP`-structure
(`mpartition_arxiv.tex:255-258`). -/
@[expose] def ofCSP {σ : FinSignature} (A' : FinRelStruct (cspSig σ) Bool) :
    FinRelStruct σ PosetEmpty where
  numVerts := A'.numVerts
  struct :=
    { interp := fun i t ↦
        PosetEmpty.ofBoolPair
          (A'.struct.interp (cspSym0 i) (t ∘ Fin.cast (cspSig_arity_sym0 i)),
           A'.struct.interp (cspSym1 i) (t ∘ Fin.cast (cspSig_arity_sym1 i))) }

@[simp] theorem ofCSP_numVerts {σ : FinSignature} (A' : FinRelStruct (cspSig σ) Bool) :
    (ofCSP A').numVerts = A'.numVerts := rfl

/-- Exact equation (`eq:emptysetcsp_equation`, `mpartition_arxiv.tex:248`):
`R_{i, 0}^{A_CSP}(t) = true ↔ 0 ⪯_∅ R_i^{A_∅}(t)`. -/
theorem toCSP_interp_sym0_iff {σ : FinSignature} (A : FinRelStruct σ PosetEmpty)
    (i : Fin σ.numRels) (t : Fin (σ.arity i) → Fin A.numVerts) :
    (toCSP A).struct.interp (cspSym0 i) (t ∘ Fin.cast (cspSig_arity_sym0 i)) = true ↔
      (.zero : PosetEmpty) ≤ A.struct.interp i t := by
  have hmod : (cspSym0 i).1 % 2 = 0 := by dsimp [cspSym0]; omega
  have hidx : (⟨(cspSym0 i).1 / 2,
      by have hj : (cspSym0 i).1 < 2 * σ.numRels := (cspSym0 i).2; omega⟩ :
      Fin σ.numRels) = i := Fin.ext (by dsimp [cspSym0]; omega)
  dsimp only [toCSP]
  simp only [hmod, ↓reduceIte, posetEmpty_toBoolPair_fst]
  exact iff_of_eq (congrArg (.zero ≤ ·) (interp_cast_eq A.struct hidx (cspSig_arity_sym0 i) t))

/-- Exact equation (`eq:emptysetcsp_equation`, `mpartition_arxiv.tex:248`):
`R_{i, 1}^{A_CSP}(t) = true ↔ 1 ⪯_∅ R_i^{A_∅}(t)`. -/
theorem toCSP_interp_sym1_iff {σ : FinSignature} (A : FinRelStruct σ PosetEmpty)
    (i : Fin σ.numRels) (t : Fin (σ.arity i) → Fin A.numVerts) :
    (toCSP A).struct.interp (cspSym1 i) (t ∘ Fin.cast (cspSig_arity_sym1 i)) = true ↔
      (.one : PosetEmpty) ≤ A.struct.interp i t := by
  have hmod : ¬ (cspSym1 i).1 % 2 = 0 := by dsimp [cspSym1]; omega
  have hidx : (⟨(cspSym1 i).1 / 2,
      by have hj : (cspSym1 i).1 < 2 * σ.numRels := (cspSym1 i).2; omega⟩ :
      Fin σ.numRels) = i := Fin.ext (by dsimp [cspSym1]; omega)
  dsimp only [toCSP]
  simp only [hmod, ↓reduceIte, posetEmpty_toBoolPair_snd]
  exact iff_of_eq (congrArg (.one ≤ ·) (interp_cast_eq A.struct hidx (cspSig_arity_sym1 i) t))

@[simp] theorem ofCSP_toCSP {σ : FinSignature} (A : FinRelStruct σ PosetEmpty) :
    ofCSP (toCSP A) = A := by
  rcases A with ⟨n, s⟩
  refine FinRelStruct.ext rfl (heq_of_eq ?_)
  ext i t
  have h0 : (⟨(cspSym0 i).1 / 2,
      by have hj : (cspSym0 i).1 < 2 * σ.numRels := (cspSym0 i).2; omega⟩ :
      Fin σ.numRels) = i := Fin.ext (by dsimp [cspSym0]; omega)
  have h1 : (⟨(cspSym1 i).1 / 2,
      by have hj : (cspSym1 i).1 < 2 * σ.numRels := (cspSym1 i).2; omega⟩ :
      Fin σ.numRels) = i := Fin.ext (by dsimp [cspSym1]; omega)
  have hm0 : (cspSym0 i).1 % 2 = 0 := by dsimp [cspSym0]; omega
  have hm1 : ¬ (cspSym1 i).1 % 2 = 0 := by dsimp [cspSym1]; omega
  dsimp [ofCSP, toCSP]
  simp only [hm0, hm1, ↓reduceIte, interp_cast_eq s h0 (cspSig_arity_sym0 i) t,
    interp_cast_eq s h1 (cspSig_arity_sym1 i) t]
  exact posetEmptyEquivBoolProd.left_inv (s.interp i t)

@[simp] theorem toCSP_ofCSP {σ : FinSignature} (A' : FinRelStruct (cspSig σ) Bool) :
    toCSP (ofCSP A') = A' := by
  rcases A' with ⟨n, s'⟩
  refine FinRelStruct.ext rfl (heq_of_eq ?_)
  ext j t
  let i : Fin σ.numRels := ⟨j.1 / 2, by have hj : j.1 < 2 * σ.numRels := j.2; omega⟩
  have htb : ∀ p : Bool × Bool, (PosetEmpty.ofBoolPair p).toBoolPair = p :=
    posetEmptyEquivBoolProd.right_inv
  dsimp [toCSP, ofCSP]
  rw [htb]
  split_ifs with hmod
  · have hj : cspSym0 i = j := Fin.ext (by dsimp [cspSym0, i]; omega)
    exact interp_cast_eq s' hj (cspSig_arity_sym0 i) t
  · have hj : cspSym1 i = j := Fin.ext (by dsimp [cspSym1, i]; omega)
    exact interp_cast_eq s' hj (cspSig_arity_sym1 i) t

/-- **Observation 3.2 (`obs:mptocsp`, `mpartition_arxiv.tex:255`)**: canonical bijection between
finite `(∅, σ)`-structures and finite Boolean relational `σ_CSP`-structures satisfying
`eq:emptysetcsp_equation`. -/
@[expose] def obs_mptocsp_equiv (σ : FinSignature) :
    FinRelStruct σ PosetEmpty ≃ FinRelStruct (cspSig σ) Bool where
  toFun := toCSP
  invFun := ofCSP
  left_inv := ofCSP_toCSP
  right_inv := toCSP_ofCSP

/-- **Observation 3.1 (`obs:mptocsp_ptime`, `mpartition_arxiv.tex:251`)**: `A_∅ ↦ A_CSP` is
computable in polynomial time by a deterministic multi-tape Turing machine. -/
theorem obs_mptocsp_ptime (σ : FinSignature) :
    ComputableInPolyTime (toCSP (σ := σ)) (encEmpty σ) (encBoolStruct (cspSig σ)) := by
  let eval (j : Fin (cspSig σ).numRels) (raw : ℕ × List (List PosetEmpty)) (xs : List ℕ) : Bool :=
    let v := rawLookup .empty (j.1 / 2) ((cspSig σ).arity j) raw xs
    if j.1 % 2 = 0 then v.toBoolPair.1 else v.toBoolPair.2
  refine computableInPolyTime_of_raw
    (computableInPolyTime_rawBuildStruct (cspSig σ)
      (ComputableInPolyTime.id' (encIn := encRaw encPosetEmpty)).fst' (eval := eval) fun j ↦ ?_)
    fun A ↦ toRaw_eq_rawBuildStruct toCSP (fun G ↦ (toRaw G).1)
      (fun j G xs ↦ eval j (toRaw G) xs) (fun _ ↦ rfl) (fun B j t ↦ ?_) A
  · have hp := ComputableInPolyTime.id'
      (encIn := encPair (encRaw encPosetEmpty) (encList encUnary))
    have hlook := computableInPolyTime_rawLookup PosetEmpty.empty (j.1 / 2)
      ((cspSig σ).arity j) hp.fst' hp.snd'
    have hproj : ComputableInPolyTime
        (fun v : PosetEmpty ↦ if j.1 % 2 = 0 then v.toBoolPair.1 else v.toBoolPair.2)
        encPosetEmpty encBool := ComputableInPolyTime.of_finite _
    exact hproj.comp hlook
  · let i : Fin σ.numRels := ⟨j.1 / 2, by have hj : j.1 < 2 * σ.numRels := j.2; omega⟩
    have hv : rawLookup PosetEmpty.empty i.1 (σ.arity i) (toRaw B) (tupleToList t) =
        B.struct.interp i t := rawLookup_toRaw .empty B i t
    simpa [eval, toCSP, i] using congrArg
      (fun v : PosetEmpty ↦ if j.1 % 2 = 0 then v.toBoolPair.1 else v.toBoolPair.2) hv

/-- Inverse reconstruction `A_CSP ↦ A_∅` is also computable in polynomial time by a deterministic
multi-tape Turing machine (`mpartition_arxiv.tex:255-261`). -/
theorem computableInPolyTime_ofCSP (σ : FinSignature) :
    ComputableInPolyTime (ofCSP (σ := σ)) (encBoolStruct (cspSig σ)) (encEmpty σ) := by
  let eval (i : Fin σ.numRels) (raw : ℕ × List (List Bool)) (xs : List ℕ) : PosetEmpty :=
    PosetEmpty.ofBoolPair
      (rawLookup false (2 * i.1) (σ.arity i) raw xs,
       rawLookup false (2 * i.1 + 1) (σ.arity i) raw xs)
  refine computableInPolyTime_of_raw
    (computableInPolyTime_rawBuildStruct σ
      (ComputableInPolyTime.id' (encIn := encRaw encBool)).fst' (eval := eval) fun i ↦ ?_)
    fun A' ↦ toRaw_eq_rawBuildStruct ofCSP (fun G ↦ (toRaw G).1)
      (fun i G xs ↦ eval i (toRaw G) xs) (fun _ ↦ rfl) (fun B' i t ↦ ?_) A'
  · have hp := ComputableInPolyTime.id' (encIn := encPair (encRaw encBool) (encList encUnary))
    have h0 := computableInPolyTime_rawLookup false (2 * i.1) (σ.arity i) hp.fst' hp.snd'
    have h1 := computableInPolyTime_rawLookup false (2 * i.1 + 1) (σ.arity i) hp.fst' hp.snd'
    have hpair : ComputableInPolyTime PosetEmpty.ofBoolPair
        (encPair encBool encBool) encPosetEmpty := ComputableInPolyTime.of_finite _
    exact hpair.comp (h0.prod h1)
  · have hcast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (r : Fin k₂ → Fin B'.numVerts),
        tupleToList (r ∘ Fin.cast hk) = tupleToList r := by
      intro k₁ k₂ hk r; subst hk; rfl
    have h0 := rawLookup_toRaw false B' (cspSym0 i) (t ∘ Fin.cast (cspSig_arity_sym0 i))
    have h1 := rawLookup_toRaw false B' (cspSym1 i) (t ∘ Fin.cast (cspSig_arity_sym1 i))
    rw [hcast (cspSig_arity_sym0 i) t] at h0
    rw [hcast (cspSig_arity_sym1 i) t] at h1
    dsimp only [eval, ofCSP]
    rw [← h0, ← h1, cspSig_arity_sym0, cspSig_arity_sym1]
    rfl

/-- Exact bijection on homomorphisms `B_∅ → A_∅` and `B_CSP → A_CSP`
(`mpartition_arxiv.tex:266-278`). -/
@[expose] def homEquivToCSP {σ : FinSignature} (B A : FinRelStruct σ PosetEmpty) :
    B.struct.Hom A.struct ≃ (toCSP B).struct.Hom (toCSP A).struct where
  toFun h :=
    { toFun := h
      map_rel' := fun j t ↦ by
        let i : Fin σ.numRels := ⟨j.1 / 2, by have hj : j.1 < 2 * σ.numRels := j.2; omega⟩
        have hpair : (B.struct.interp i t).toBoolPair ≤ (A.struct.interp i (h ∘ t)).toBoolPair :=
          posetEmptyEquivBoolProd.map_rel_iff.mpr (h.map_rel i t)
        dsimp [toCSP]
        split_ifs
        · exact hpair.1
        · exact hpair.2 }
  invFun h :=
    { toFun := h
      map_rel' := fun i t ↦ by
        let fn : Fin B.numVerts → Fin A.numVerts := h
        refine posetEmptyEquivBoolProd.map_rel_iff.mp ⟨?_, ?_⟩
        · rw [Bool.le_iff_imp]
          change (B.struct.interp i t).toBoolPair.1 = true →
            (A.struct.interp i (fn ∘ t)).toBoolPair.1 = true
          rw [posetEmpty_toBoolPair_fst, posetEmpty_toBoolPair_fst,
            ← toCSP_interp_sym0_iff B i t, ← toCSP_interp_sym0_iff A i (fn ∘ t)]
          exact h.map_bool
        · rw [Bool.le_iff_imp]
          change (B.struct.interp i t).toBoolPair.2 = true →
            (A.struct.interp i (fn ∘ t)).toBoolPair.2 = true
          rw [posetEmpty_toBoolPair_snd, posetEmpty_toBoolPair_snd,
            ← toCSP_interp_sym1_iff B i t, ← toCSP_interp_sym1_iff A i (fn ∘ t)]
          exact h.map_bool }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- `B_∅ ∈ MP_∅^σ(A_∅) ↔ B_CSP ∈ CSP^{σ_CSP}(A_CSP)` (`mpartition_arxiv.tex:263`). -/
theorem hom_toCSP_iff {σ : FinSignature} (B A : FinRelStruct σ PosetEmpty) :
    Nonempty ((toCSP B).struct.Hom (toCSP A).struct) ↔ Nonempty (B.struct.Hom A.struct) :=
  (homEquivToCSP B A).symm.nonempty_congr

/-- Problem-level polynomial-time equivalence `MP_∅^σ(A) ≡_P CSP^{σ_CSP}(toCSP A)`. -/
theorem polyTimeEquiv_mpEmpty_csp (σ : FinSignature) (A : FinRelStruct σ PosetEmpty) :
    PolyTimeEquiv (encEmpty σ) (encBoolStruct (cspSig σ))
      (MPEmpty σ A) (CSP (cspSig σ) (toCSP A)) :=
  ⟨⟨toCSP, obs_mptocsp_ptime σ, fun B ↦ (hom_toCSP_iff B A).symm⟩,
   ⟨ofCSP, computableInPolyTime_ofCSP σ, fun B' ↦ by
     have h := hom_toCSP_iff (ofCSP B') A
     rw [toCSP_ofCSP] at h
     exact h⟩⟩

/-- **Theorem 3.3 (`thm:mptocsp`, `mpartition_arxiv.tex:260`)**: for every finite signature `σ`,
the problem families `MP_∅^σ` and `CSP^{σ_CSP}` are polynomial-time equivalent. -/
theorem thm_mptocsp (σ : FinSignature) :
    FamilyPolyTimeEquiv
      (encEmpty σ) (encEmpty σ) (MPEmpty σ)
      (encBoolStruct (cspSig σ)) (encBoolStruct (cspSig σ)) (CSP (cspSig σ)) :=
  ⟨⟨toCSP, obs_mptocsp_ptime σ, fun A _ ↦ ⟨trivial, polyTimeEquiv_mpEmpty_csp σ A⟩⟩,
   ⟨ofCSP, computableInPolyTime_ofCSP σ, fun A' _ ↦
     ⟨trivial, by
       have h := (polyTimeEquiv_mpEmpty_csp σ (ofCSP A')).symm
       rw [toCSP_ofCSP] at h
       exact h⟩⟩⟩

/-- Corollary of Theorem 3.3 (`mpartition_arxiv.tex:90,260`): `MP_∅^σ` has a `P`/`NP`-complete
dichotomy if and only if `CSP^{σ_CSP}` has a `P`/`NP`-complete dichotomy. -/
theorem hasPNPDichotomy_mpEmpty_iff_csp (σ : FinSignature) :
    HasPNPDichotomy (encEmpty σ) (MPEmpty σ) ↔
      HasPNPDichotomy (encBoolStruct (cspSig σ)) (CSP (cspSig σ)) :=
  (thm_mptocsp σ).hasPNPDichotomy_iff

/-- `A_∅` is a core if and only if `A_CSP` is a core (`mpartition_arxiv.tex:293`). -/
theorem isCore_toCSP_iff {σ : FinSignature} (A : FinRelStruct σ PosetEmpty) :
    (toCSP A).struct.IsCore ↔ A.struct.IsCore :=
  ⟨fun h f ↦ h (homEquivToCSP A A f), fun h g ↦ h ((homEquivToCSP A A).symm g)⟩

/-- **Proposition 3.4 (`mpartition_arxiv.tex:288`)** for `01`-structures: every finite
`(01, σ)`-structure admits a core homomorphically equivalent to it and embedding into it, unique up
to isomorphism. -/
theorem prop_exists_unique_core_01 {σ : FinSignature} (A : FinRelStruct σ Poset01) :
    ∃ C : FinRelStruct σ Poset01,
      C.struct.IsCore ∧
      A.struct.HomEquiv C.struct ∧
      Nonempty (C.struct.Embed A.struct) ∧
      C.numVerts ≤ A.numVerts ∧
      ∀ C' : FinRelStruct σ Poset01, C'.struct.IsCore → A.struct.HomEquiv C'.struct →
        Nonempty (C.struct.Iso C'.struct) :=
  A.exists_core

/-- **Proposition 3.4 (`mpartition_arxiv.tex:288`)** for `⋆`-structures: every finite
`(⋆, σ)`-structure admits a core homomorphically equivalent to it and embedding into it, unique up
to isomorphism. -/
theorem prop_exists_unique_core_star {σ : FinSignature} (A : FinRelStruct σ PosetStar) :
    ∃ C : FinRelStruct σ PosetStar,
      C.struct.IsCore ∧
      A.struct.HomEquiv C.struct ∧
      Nonempty (C.struct.Embed A.struct) ∧
      C.numVerts ≤ A.numVerts ∧
      ∀ C' : FinRelStruct σ PosetStar, C'.struct.IsCore → A.struct.HomEquiv C'.struct →
        Nonempty (C.struct.Iso C'.struct) :=
  A.exists_core

/-- **Proposition 3.4 (`mpartition_arxiv.tex:288`)** for `∅`-structures: every finite
`(∅, σ)`-structure admits a core homomorphically equivalent to it and embedding into it, unique up
to isomorphism. -/
theorem prop_exists_unique_core_empty {σ : FinSignature} (A : FinRelStruct σ PosetEmpty) :
    ∃ C : FinRelStruct σ PosetEmpty,
      C.struct.IsCore ∧
      A.struct.HomEquiv C.struct ∧
      Nonempty (C.struct.Embed A.struct) ∧
      C.numVerts ≤ A.numVerts ∧
      ∀ C' : FinRelStruct σ PosetEmpty, C'.struct.IsCore → A.struct.HomEquiv C'.struct →
        Nonempty (C.struct.Iso C'.struct) :=
  A.exists_core

end Papers.arxiv_2107_13809
