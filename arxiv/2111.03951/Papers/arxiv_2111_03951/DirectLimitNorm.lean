module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Zawiślak, "The Lehmer factorial norm
   on $S_{n}$", arXiv:2111.03951, https://arxiv.org/abs/2111.03951. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paweł Zawiślak, "The Lehmer factorial norm on
$S_{n}$", arXiv:2111.03951 (v1), https://arxiv.org/abs/2111.03951. Original paper copyright (c)
2021 Paweł Zawiślak, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03951.LehmerNorm
public import PaperLib.Combinatorics.DoubleSchubert.FinitaryPerm
public import TauCeti.Algebra.Colimit.DirectLimit

/-!
# Direct Limit Isomorphism $\varinjlim(S_n, \iota_n) \cong S_\infty$ and Extension of
$\mathcal{LF}_2$

This module formalizes Theorem `\ref{thm:AllPermutations}` and the resulting extension of
$\mathcal{LF}_2$ to $S_\infty$ (`Combinatorics.DoubleSchubert.SymmInf := Equiv.Perm.finitary ℕ`)
from Section 4 of Paweł Zawiślak, *The Lehmer factorial norm on
$S_n$* (`arXiv:2111.03951v1`):

1. **Standard and shift directed systems**: `lehmerStdEmb` ($j_n : S_n \to^* S_{n+1}$ fixing the
   last element), `stdTransition`, `shiftTransition` (iterating `lehmerShiftEmb` $\iota_n$), and
   their `DirectedSystem` instances over `ℕ`.
2. **Direct limit identification**:
   - `stdDirectLimitMulEquivSymmInf`: $\varinjlim (S_n, j_n) \simeq^* S_\infty$, constructed using
     the minimal support bound $K(w)$ (`Nat.find (exists_mem_symmSubgroup w)`).
   - `lehmerRevConj`: conjugation by $\bar{e}_n = \mathrm{Fin.revPerm}$ and the commuting square
     `lehmerRevConj_lehmerShiftEmb` ($t_{n+1} \circ \iota_n = j_n \circ t_n$).
   - `shiftDirectLimitMulEquivSymmInf`: $\varinjlim (S_n, \iota_n) \simeq^* S_\infty$.
3. **Extension of $\mathcal{LF}_2$ and infinite reversed Lehmer code on $S_\infty$**:
   - `lehmerFactorialNormDirectLimit` and `lehmerFactorialNormInf`: well-defined extension of
     $\mathcal{LF}_2$ to $\varinjlim (S_n, \iota_n)$ and $S_\infty$, satisfying the group norm
     axioms (`lehmerFactorialNormInf_eq_zero_iff`, `lehmerFactorialNormInf_inv`,
     `lehmerFactorialNormInf_mul_le`).
   - `infRevCode`: the infinite reversed Lehmer code $(k_0(w), k_1(w), \dots)$ along the
     $(S_n, \iota_n)$ tower, together with its characterization of `SymmInf` and
     `lehmerFactorialNormInf`.

## Main declarations

- `Papers.arxiv_2111_03951.lehmerStdEmb`, `Papers.arxiv_2111_03951.stdTransition`,
  `Papers.arxiv_2111_03951.shiftTransition`: transition homomorphisms for $(S_n, j_n)$ and
  $(S_n, \iota_n)$.
- `Papers.arxiv_2111_03951.stdDirectLimitMulEquivSymmInf`,
  `Papers.arxiv_2111_03951.lehmerRevConj`,
  `Papers.arxiv_2111_03951.lehmerRevConj_lehmerShiftEmb`,
  `Papers.arxiv_2111_03951.shiftDirectLimitMulEquivStd`,
  `Papers.arxiv_2111_03951.shiftDirectLimitMulEquivSymmInf`: proof of Theorem
  `\ref{thm:AllPermutations}`.
- `Papers.arxiv_2111_03951.shiftInfEmb`,
  `Papers.arxiv_2111_03951.lehmerFactorialNormDirectLimit`,
  `Papers.arxiv_2111_03951.lehmerFactorialNormInf`,
  `Papers.arxiv_2111_03951.lehmerFactorialNormInf_shiftInfEmb`,
  `Papers.arxiv_2111_03951.lehmerFactorialNormInf_eq_zero_iff`,
  `Papers.arxiv_2111_03951.lehmerFactorialNormInf_inv`,
  `Papers.arxiv_2111_03951.lehmerFactorialNormInf_mul_le`: extension of $\mathcal{LF}_2$ to
  $S_\infty$.
- `Papers.arxiv_2111_03951.infRevCode`,
  `Papers.arxiv_2111_03951.infRevCode_shiftInfEmb`,
  `Papers.arxiv_2111_03951.infRevCode_injective`,
  `Papers.arxiv_2111_03951.exists_infRevCode_eq`,
  `Papers.arxiv_2111_03951.lehmerFactorialNormInf_eq_sum_range`: infinite reversed Lehmer code
  on $S_\infty$.

## Source correspondence

`arXiv:2111.03951v1`:

- `\label{thm:AllPermutations}`:
  `Papers.arxiv_2111_03951.stdDirectLimitMulEquivSymmInf`,
  `Papers.arxiv_2111_03951.lehmerRevConj_lehmerShiftEmb`,
  `Papers.arxiv_2111_03951.shiftDirectLimitMulEquivSymmInf`.
- Section 4 remark on $\mathcal{LF}_2$ as a norm on $S_\infty$:
  `Papers.arxiv_2111_03951.lehmerFactorialNormDirectLimit`,
  `Papers.arxiv_2111_03951.lehmerFactorialNormInf`,
  `Papers.arxiv_2111_03951.lehmerFactorialNormInf_eq_zero_iff`,
  `Papers.arxiv_2111_03951.lehmerFactorialNormInf_inv`,
  `Papers.arxiv_2111_03951.lehmerFactorialNormInf_mul_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03951

open Equiv Equiv.Perm Combinatorics.DoubleSchubert

section DirectedSystems

/-- The standard inclusion $j_n : S_n \to^* S_{n+1}$ fixing the last element `Fin.last n` and
acting as $\sigma$ on `i.castSucc`. -/
def lehmerStdEmb (n : ℕ) : Perm (Fin n) →* Perm (Fin (n + 1)) where
  toFun σ :=
    { toFun := Fin.lastCases (Fin.last n) (fun i ↦ (σ i).castSucc)
      invFun := Fin.lastCases (Fin.last n) (fun i ↦ (σ⁻¹ i).castSucc)
      left_inv := fun x ↦ Fin.lastCases (by simp) (fun i ↦ by simp) x
      right_inv := fun x ↦ Fin.lastCases (by simp) (fun i ↦ by simp) x }
  map_one' := by
    ext x
    refine Fin.lastCases ?_ ?_ x <;> simp
  map_mul' σ τ := by
    ext x
    refine Fin.lastCases ?_ ?_ x <;> simp

@[simp, grind =]
theorem lehmerStdEmb_apply_castSucc {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    lehmerStdEmb n σ i.castSucc = (σ i).castSucc := by
  simp [lehmerStdEmb]

@[simp, grind =]
theorem lehmerStdEmb_apply_last {n : ℕ} (σ : Perm (Fin n)) :
    lehmerStdEmb n σ (Fin.last n) = Fin.last n := by
  simp [lehmerStdEmb]

/-- Compatibility of `ofPermFin` with the standard inclusion $j_n$. -/
@[simp, grind =]
theorem ofPermFin_lehmerStdEmb (n : ℕ) (σ : Perm (Fin n)) :
    ofPermFin (n + 1) (lehmerStdEmb n σ) = ofPermFin n σ := by
  ext i
  rw [coe_ofPermFin, coe_ofPermFin]
  by_cases hin : i < n
  · have hin1 : i < n + 1 := Nat.lt_succ_of_lt hin
    rw [dite_eq_left hin1, dite_eq_left hin]
    have hidx : (⟨i, hin1⟩ : Fin (n + 1)) = (⟨i, hin⟩ : Fin n).castSucc := rfl
    rw [hidx, lehmerStdEmb_apply_castSucc, Fin.val_castSucc]
  · rw [dite_eq_right hin]
    by_cases hin1 : i < n + 1
    · have hieq : i = n := by omega
      subst hieq
      rw [dite_eq_left hin1]
      have hidx : (⟨i, hin1⟩ : Fin (i + 1)) = Fin.last i := rfl
      rw [hidx, lehmerStdEmb_apply_last, Fin.val_last]
    · rw [dite_eq_right hin1]

/-- Transition homomorphisms $j_{m, n} : S_m \to^* S_n$ for $m \le n$ iterating `lehmerStdEmb`. -/
def stdTransition (m n : ℕ) (h : m ≤ n) : Perm (Fin m) →* Perm (Fin n) :=
  Nat.leRec (motive := fun k _ ↦ Perm (Fin m) →* Perm (Fin k))
    (MonoidHom.id (Perm (Fin m)))
    (fun {k} _ ih ↦ (lehmerStdEmb k).comp ih)
    h

@[simp, grind =]
theorem stdTransition_self (m : ℕ) (σ : Perm (Fin m)) :
    stdTransition m m le_rfl σ = σ := by
  simp [stdTransition]

@[simp, grind =]
theorem stdTransition_succ {m n : ℕ} (h : m ≤ n) (σ : Perm (Fin m)) :
    stdTransition m (n + 1) (Nat.le_succ_of_le h) σ =
      lehmerStdEmb n (stdTransition m n h σ) := by
  change (Nat.leRec (motive := fun k _ ↦ Perm (Fin m) →* Perm (Fin k))
    (MonoidHom.id (Perm (Fin m))) (fun {k} _ ih ↦ (lehmerStdEmb k).comp ih) (Nat.le.step h)) σ = _
  rw [Nat.leRec_succ]
  rfl

theorem stdTransition_trans {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) (σ : Perm (Fin m)) :
    stdTransition k n hkn (stdTransition m k hmk σ) =
      stdTransition m n (hmk.trans hkn) σ := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ l hkl ih =>
    rw [stdTransition_succ hkl, stdTransition_succ (hmk.trans hkl), ih]

instance instDirectedSystemStd :
    DirectedSystem (fun n : ℕ ↦ Perm (Fin n)) (stdTransition · · ·) where
  map_self {_} x := stdTransition_self _ x
  map_map {_ _ _} hmk hkn σ := stdTransition_trans hmk hkn σ

/-- Compatibility of `ofPermFin` with `stdTransition`. -/
@[simp, grind =]
theorem ofPermFin_stdTransition {m n : ℕ} (h : m ≤ n) (σ : Perm (Fin m)) :
    ofPermFin n (stdTransition m n h σ) = ofPermFin m σ := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [stdTransition_succ hmk, ofPermFin_lehmerStdEmb, ih]

/-- Transition homomorphisms $\iota_{m, n} : S_m \to^* S_n$ for $m \le n$ iterating
`lehmerShiftEmb`. -/
def shiftTransition (m n : ℕ) (h : m ≤ n) : Perm (Fin m) →* Perm (Fin n) :=
  Nat.leRec (motive := fun k _ ↦ Perm (Fin m) →* Perm (Fin k))
    (MonoidHom.id (Perm (Fin m)))
    (fun {k} _ ih ↦ (lehmerShiftEmb k).comp ih)
    h

@[simp, grind =]
theorem shiftTransition_self (m : ℕ) (σ : Perm (Fin m)) :
    shiftTransition m m le_rfl σ = σ := by
  simp [shiftTransition]

@[simp, grind =]
theorem shiftTransition_succ {m n : ℕ} (h : m ≤ n) (σ : Perm (Fin m)) :
    shiftTransition m (n + 1) (Nat.le_succ_of_le h) σ =
      lehmerShiftEmb n (shiftTransition m n h σ) := by
  change (Nat.leRec (motive := fun k _ ↦ Perm (Fin m) →* Perm (Fin k))
    (MonoidHom.id (Perm (Fin m))) (fun {k} _ ih ↦ (lehmerShiftEmb k).comp ih) (Nat.le.step h)) σ = _
  rw [Nat.leRec_succ]
  rfl

theorem shiftTransition_trans {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) (σ : Perm (Fin m)) :
    shiftTransition k n hkn (shiftTransition m k hmk σ) =
      shiftTransition m n (hmk.trans hkn) σ := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ l hkl ih =>
    rw [shiftTransition_succ hkl, shiftTransition_succ (hmk.trans hkl), ih]

instance instDirectedSystemShift :
    DirectedSystem (fun n : ℕ ↦ Perm (Fin n)) (shiftTransition · · ·) where
  map_self {_} x := shiftTransition_self _ x
  map_map {_ _ _} hmk hkn σ := shiftTransition_trans hmk hkn σ

/-- Every transition map `shiftTransition m n h` preserves the Lehmer factorial norm
$\mathcal{LF}_2$. -/
@[simp, grind =]
theorem lehmerFactorialNorm_shiftTransition {m n : ℕ} (h : m ≤ n) (σ : Perm (Fin m)) :
    lehmerFactorialNorm (shiftTransition m n h σ) = lehmerFactorialNorm σ := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [shiftTransition_succ hmk, lehmerFactorialNorm_lehmerShiftEmb, ih]

end DirectedSystems

section AllPermutationsTheorem

/-- Canonical group homomorphism $\varinjlim(S_n, j_n) \to^* S_\infty$ induced by `ofPermFin`. -/
noncomputable def stdDirectLimitToSymmInf :
    _root_.DirectLimit (fun n : ℕ ↦ Perm (Fin n)) (stdTransition · · ·) →* SymmInf :=
  TauCeti.DirectLimit.Monoid.lift (fun n : ℕ ↦ Perm (Fin n)) (stdTransition · · ·)
    ofPermFin (fun _ _ h σ ↦ ofPermFin_stdTransition h σ)

theorem stdDirectLimitToSymmInf_of (n : ℕ) (σ : Perm (Fin n)) :
    stdDirectLimitToSymmInf
      (TauCeti.DirectLimit.Monoid.of (fun k : ℕ ↦ Perm (Fin k)) (stdTransition · · ·) n σ) =
      ofPermFin n σ :=
  TauCeti.DirectLimit.Monoid.lift_of ofPermFin (fun _ _ h ρ ↦ ofPermFin_stdTransition h ρ) n σ

@[simp, grind =]
theorem stdDirectLimitToSymmInf_mk (n : ℕ) (σ : Perm (Fin n)) :
    stdDirectLimitToSymmInf ⟦⟨n, σ⟩⟧ = ofPermFin n σ := by
  rw [← TauCeti.DirectLimit.Monoid.of_apply (G := fun k : ℕ ↦ Perm (Fin k))
    (f := (stdTransition · · ·)) n σ]
  exact stdDirectLimitToSymmInf_of n σ

/-- `stdDirectLimitToSymmInf` is injective. -/
theorem stdDirectLimitToSymmInf_injective : Function.Injective stdDirectLimitToSymmInf := by
  intro x y hxy
  obtain ⟨m, σ, rfl⟩ := _root_.DirectLimit.exists_eq_mk (stdTransition · · ·) x
  obtain ⟨n, τ, rfl⟩ := _root_.DirectLimit.exists_eq_mk (stdTransition · · ·) y
  let k := max m n
  have hmk : m ≤ k := le_max_left m n
  have hnk : n ≤ k := le_max_right m n
  have h1 : stdDirectLimitToSymmInf ⟦⟨m, σ⟩⟧ = ofPermFin m σ :=
    TauCeti.DirectLimit.Monoid.lift_mk ofPermFin (fun _ _ h ρ ↦ ofPermFin_stdTransition h ρ) m σ
  have h2 : stdDirectLimitToSymmInf ⟦⟨n, τ⟩⟧ = ofPermFin n τ :=
    TauCeti.DirectLimit.Monoid.lift_mk ofPermFin (fun _ _ h ρ ↦ ofPermFin_stdTransition h ρ) n τ
  rw [h1, h2, ← ofPermFin_stdTransition hmk σ, ← ofPermFin_stdTransition hnk τ] at hxy
  have heq : stdTransition m k hmk σ = stdTransition n k hnk τ := ofPermFin_injective k hxy
  rw [_root_.DirectLimit.eq_of_le (f := (stdTransition · · ·)) ⟨m, σ⟩ k hmk,
    _root_.DirectLimit.eq_of_le (f := (stdTransition · · ·)) ⟨n, τ⟩ k hnk, heq]

/-- Group isomorphism $\varinjlim (S_n, j_n) \simeq^* S_\infty$ from the proof of Theorem
`\ref{thm:AllPermutations}`. -/
noncomputable def stdDirectLimitMulEquivSymmInf :
    _root_.DirectLimit (fun n : ℕ ↦ Perm (Fin n)) (stdTransition · · ·) ≃* SymmInf :=
  MulEquiv.ofBijective stdDirectLimitToSymmInf
    ⟨stdDirectLimitToSymmInf_injective, fun w ↦ by
      classical
      let K := Nat.find (exists_mem_symmSubgroup w)
      have hK : w ∈ symmSubgroup K := Nat.find_spec (exists_mem_symmSubgroup w)
      refine ⟨TauCeti.DirectLimit.Monoid.of (fun n : ℕ ↦ Perm (Fin n)) (stdTransition · · ·) K
        (symmSubgroupEquivPermFin K ⟨w, hK⟩), ?_⟩
      rw [stdDirectLimitToSymmInf_of]
      exact ofPermFin_symmSubgroupEquivPermFin K ⟨w, hK⟩⟩

/-- Conjugation automorphism $t_n(\sigma) = \bar{e}_n \sigma \bar{e}_n^{-1}$ of
`Perm (Fin n)` by the reversal permutation `Fin.revPerm`. -/
def lehmerRevConj (n : ℕ) : Perm (Fin n) ≃* Perm (Fin n) :=
  MulAut.conj (Fin.revPerm : Perm (Fin n))

@[simp, grind =]
theorem lehmerRevConj_apply {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    lehmerRevConj n σ i = (σ i.rev).rev := by
  simp [lehmerRevConj, MulAut.conj_apply]

@[simp, grind =]
theorem lehmerRevConj_symm {n : ℕ} :
    (lehmerRevConj n).symm = lehmerRevConj n := by
  ext σ i
  simp [lehmerRevConj, MulAut.conj_apply]

@[simp, grind =]
theorem lehmerRevConj_lehmerRevConj {n : ℕ} (σ : Perm (Fin n)) :
    lehmerRevConj n (lehmerRevConj n σ) = σ := by
  ext i
  simp

/-- Commutative square $t_{n+1} \circ \iota_n = j_n \circ t_n$ from the proof of Theorem
`\ref{thm:AllPermutations}`. -/
theorem lehmerRevConj_lehmerShiftEmb (n : ℕ) (σ : Perm (Fin n)) :
    lehmerRevConj (n + 1) (lehmerShiftEmb n σ) = lehmerStdEmb n (lehmerRevConj n σ) := by
  ext x
  have hx : ∀ y : Fin (n + 1),
      lehmerRevConj (n + 1) (lehmerShiftEmb n σ) y.rev =
        lehmerStdEmb n (lehmerRevConj n σ) y.rev := by
    intro y
    refine Fin.cases ?_ ?_ y
    · rw [lehmerRevConj_apply, Fin.rev_rev, lehmerShiftEmb_apply_zero, Fin.rev_zero,
        lehmerStdEmb_apply_last]
    · intro i
      have hrev1 : i.succ.rev = i.rev.castSucc := Fin.rev_succ i
      have hrev2 : (σ i).succ.rev = (σ i).rev.castSucc := Fin.rev_succ (σ i)
      rw [lehmerRevConj_apply, Fin.rev_rev, lehmerShiftEmb_apply_succ, hrev2, hrev1,
        lehmerStdEmb_apply_castSucc, lehmerRevConj_apply, Fin.rev_rev]
  exact congrArg Fin.val (by simpa only [Fin.rev_rev] using hx x.rev)

/-- Naturality of `lehmerRevConj` along the transition homomorphisms `shiftTransition` and
`stdTransition`. -/
theorem lehmerRevConj_shiftTransition {m n : ℕ} (h : m ≤ n) (σ : Perm (Fin m)) :
    lehmerRevConj n (shiftTransition m n h σ) = stdTransition m n h (lehmerRevConj m σ) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [shiftTransition_succ hmk, lehmerRevConj_lehmerShiftEmb, ih, stdTransition_succ hmk]

/-- Canonical forward homomorphism $\varinjlim(S_n, \iota_n) \to^* \varinjlim(S_n, j_n)$ induced
by the conjugation maps $t_n$. -/
noncomputable def shiftDirectLimitToStd :
    _root_.DirectLimit (fun n : ℕ ↦ Perm (Fin n)) (shiftTransition · · ·) →*
      _root_.DirectLimit (fun n : ℕ ↦ Perm (Fin n)) (stdTransition · · ·) :=
  TauCeti.DirectLimit.Monoid.lift (fun n : ℕ ↦ Perm (Fin n)) (shiftTransition · · ·)
    (fun n ↦ (TauCeti.DirectLimit.Monoid.of (fun k : ℕ ↦ Perm (Fin k))
      (stdTransition · · ·) n).comp (lehmerRevConj n).toMonoidHom)
    (fun _ _ h σ ↦ by
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
        lehmerRevConj_shiftTransition]
      exact TauCeti.DirectLimit.Monoid.of_f h _)

/-- Canonical inverse homomorphism $\varinjlim(S_n, j_n) \to^* \varinjlim(S_n, \iota_n)$ induced
by the conjugation maps $t_n$. -/
noncomputable def stdDirectLimitToShift :
    _root_.DirectLimit (fun n : ℕ ↦ Perm (Fin n)) (stdTransition · · ·) →*
      _root_.DirectLimit (fun n : ℕ ↦ Perm (Fin n)) (shiftTransition · · ·) :=
  TauCeti.DirectLimit.Monoid.lift (fun n : ℕ ↦ Perm (Fin n)) (stdTransition · · ·)
    (fun n ↦ (TauCeti.DirectLimit.Monoid.of (fun k : ℕ ↦ Perm (Fin k))
      (shiftTransition · · ·) n).comp (lehmerRevConj n).toMonoidHom)
    (fun m n h σ ↦ by
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
      have hsq : lehmerRevConj n (stdTransition m n h σ) =
          shiftTransition m n h (lehmerRevConj m σ) := by
        have h1 := lehmerRevConj_shiftTransition h (lehmerRevConj m σ)
        rw [lehmerRevConj_lehmerRevConj] at h1
        exact (congrArg (lehmerRevConj n) h1).symm.trans (lehmerRevConj_lehmerRevConj _)
      rw [hsq]
      exact TauCeti.DirectLimit.Monoid.of_f h _)

/-- Canonical group isomorphism $\varinjlim(S_n, \iota_n) \simeq^* \varinjlim(S_n, j_n)$ induced by
the conjugation maps $t_n$. -/
noncomputable def shiftDirectLimitMulEquivStd :
    _root_.DirectLimit (fun n : ℕ ↦ Perm (Fin n)) (shiftTransition · · ·) ≃*
      _root_.DirectLimit (fun n : ℕ ↦ Perm (Fin n)) (stdTransition · · ·) :=
  MulEquiv.ofBijective shiftDirectLimitToStd
    ⟨fun x y hxy ↦ by
      have hleft : ∀ z : _root_.DirectLimit (fun n : ℕ ↦ Perm (Fin n)) (shiftTransition · · ·),
          stdDirectLimitToShift (shiftDirectLimitToStd z) = z := fun z ↦ by
        induction z using _root_.DirectLimit.induction with
        | _ n σ =>
          rw [← TauCeti.DirectLimit.Monoid.of_apply (G := fun k : ℕ ↦ Perm (Fin k))
            (f := (shiftTransition · · ·)) n σ]
          simp only [shiftDirectLimitToStd, stdDirectLimitToShift,
            TauCeti.DirectLimit.Monoid.lift_of, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
            Function.comp_apply, lehmerRevConj_lehmerRevConj]
      rw [← hleft x, ← hleft y, hxy],
     fun y ↦ by
      refine ⟨stdDirectLimitToShift y, ?_⟩
      induction y using _root_.DirectLimit.induction with
      | _ n σ =>
        rw [← TauCeti.DirectLimit.Monoid.of_apply (G := fun k : ℕ ↦ Perm (Fin k))
          (f := (stdTransition · · ·)) n σ]
        simp only [shiftDirectLimitToStd, stdDirectLimitToShift,
          TauCeti.DirectLimit.Monoid.lift_of, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
          Function.comp_apply, lehmerRevConj_lehmerRevConj]⟩

/-- Theorem `\ref{thm:AllPermutations}`: the direct limit of the directed system of symmetric
groups $(S_n, \iota_n)$ is canonically isomorphic to $S_\infty$ (`SymmInf`). -/
noncomputable def shiftDirectLimitMulEquivSymmInf :
    _root_.DirectLimit (fun n : ℕ ↦ Perm (Fin n)) (shiftTransition · · ·) ≃* SymmInf :=
  shiftDirectLimitMulEquivStd.trans stdDirectLimitMulEquivSymmInf

end AllPermutationsTheorem

section NormOnSymmInf

/-- The canonical embedding $S_n \to^* S_\infty$ compatible with the shift transitions $\iota_n$. -/
noncomputable def shiftInfEmb (n : ℕ) : Perm (Fin n) →* SymmInf :=
  shiftDirectLimitMulEquivSymmInf.toMonoidHom.comp
    (TauCeti.DirectLimit.Monoid.of (fun k : ℕ ↦ Perm (Fin k)) (shiftTransition · · ·) n)

theorem shiftInfEmb_eq_ofPermFin_lehmerRevConj (n : ℕ) (σ : Perm (Fin n)) :
    shiftInfEmb n σ = ofPermFin n (lehmerRevConj n σ) := by
  change stdDirectLimitToSymmInf
      (shiftDirectLimitToStd
        (TauCeti.DirectLimit.Monoid.of (fun k : ℕ ↦ Perm (Fin k))
          (shiftTransition · · ·) n σ)) =
    ofPermFin n (lehmerRevConj n σ)
  rw [shiftDirectLimitToStd, TauCeti.DirectLimit.Monoid.lift_of, MonoidHom.coe_comp,
    MulEquiv.coe_toMonoidHom, Function.comp_apply, stdDirectLimitToSymmInf_of]

/-- `shiftInfEmb n` is compatible with the shift transition maps `shiftTransition`. -/
@[simp, grind =]
theorem shiftInfEmb_shiftTransition {m n : ℕ} (h : m ≤ n) (σ : Perm (Fin m)) :
    shiftInfEmb n (shiftTransition m n h σ) = shiftInfEmb m σ := by
  simp only [shiftInfEmb, MonoidHom.coe_comp, Function.comp_apply]
  rw [TauCeti.DirectLimit.Monoid.of_f (G := fun k : ℕ ↦ Perm (Fin k))
    (f := (shiftTransition · · ·)) h σ]

/-- `shiftInfEmb n` is injective for every $n \in \mathbb{N}$. -/
theorem shiftInfEmb_injective (n : ℕ) : Function.Injective (shiftInfEmb n) := fun σ τ h ↦ by
  rw [shiftInfEmb_eq_ofPermFin_lehmerRevConj, shiftInfEmb_eq_ofPermFin_lehmerRevConj] at h
  exact (lehmerRevConj n).injective (ofPermFin_injective n h)

/-- Every finitary permutation $w \in S_\infty$ lies in the image of `shiftInfEmb n` for some
$n \in \mathbb{N}$. -/
theorem exists_shiftInfEmb (w : SymmInf) : ∃ (n : ℕ) (σ : Perm (Fin n)), shiftInfEmb n σ = w := by
  obtain ⟨n, σ, hσ⟩ :=
    _root_.DirectLimit.exists_eq_mk (shiftTransition · · ·) (shiftDirectLimitMulEquivSymmInf.symm w)
  refine ⟨n, σ, ?_⟩
  simp only [shiftInfEmb, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
  rw [TauCeti.DirectLimit.Monoid.of_apply (G := fun k : ℕ ↦ Perm (Fin k))
    (f := (shiftTransition · · ·)) n σ, ← hσ, shiftDirectLimitMulEquivSymmInf.apply_symm_apply]

/-- Extension of the Lehmer factorial norm $\mathcal{LF}_2$ to the direct limit
$\varinjlim (S_n, \iota_n)$. -/
def lehmerFactorialNormDirectLimit :
    _root_.DirectLimit (fun n : ℕ ↦ Perm (Fin n)) (shiftTransition · · ·) → ℕ :=
  _root_.DirectLimit.lift (shiftTransition · · ·)
    (fun _ σ ↦ lehmerFactorialNorm σ)
    (fun _ _ h σ ↦ (lehmerFactorialNorm_shiftTransition h σ).symm)

theorem lehmerFactorialNormDirectLimit_of (n : ℕ) (σ : Perm (Fin n)) :
    lehmerFactorialNormDirectLimit
      (TauCeti.DirectLimit.Monoid.of (fun k : ℕ ↦ Perm (Fin k)) (shiftTransition · · ·) n σ) =
      lehmerFactorialNorm σ := by
  rw [TauCeti.DirectLimit.Monoid.of_apply (G := fun k : ℕ ↦ Perm (Fin k))
    (f := (shiftTransition · · ·)) n σ]
  rfl

@[simp, grind =]
theorem lehmerFactorialNormDirectLimit_mk (n : ℕ) (σ : Perm (Fin n)) :
    lehmerFactorialNormDirectLimit ⟦⟨n, σ⟩⟧ = lehmerFactorialNorm σ := rfl

/-- The Lehmer factorial norm $\mathcal{LF}_2 : S_\infty \to \mathbb{N}$ induced by the
isomorphism $\varinjlim (S_n, \iota_n) \simeq^* S_\infty$. -/
noncomputable def lehmerFactorialNormInf (w : SymmInf) : ℕ :=
  lehmerFactorialNormDirectLimit (shiftDirectLimitMulEquivSymmInf.symm w)

@[simp, grind =]
theorem lehmerFactorialNormInf_shiftInfEmb (n : ℕ) (σ : Perm (Fin n)) :
    lehmerFactorialNormInf (shiftInfEmb n σ) = lehmerFactorialNorm σ := by
  rw [lehmerFactorialNormInf]
  have hsymm : shiftDirectLimitMulEquivSymmInf.symm (shiftInfEmb n σ) =
      TauCeti.DirectLimit.Monoid.of (fun k : ℕ ↦ Perm (Fin k)) (shiftTransition · · ·) n σ :=
    shiftDirectLimitMulEquivSymmInf.symm_apply_apply _
  rw [hsymm, lehmerFactorialNormDirectLimit_of]

@[simp, grind =]
theorem lehmerFactorialNormInf_one : lehmerFactorialNormInf 1 = 0 := by
  rw [← (shiftInfEmb 0).map_one, lehmerFactorialNormInf_shiftInfEmb, lehmerFactorialNorm_one]

/-- Positive definiteness of $\mathcal{LF}_2$ on $S_\infty$: $\mathcal{LF}_2(w) = 0 \iff w = 1$. -/
@[simp, grind =]
theorem lehmerFactorialNormInf_eq_zero_iff {w : SymmInf} :
    lehmerFactorialNormInf w = 0 ↔ w = 1 := by
  obtain ⟨n, σ, rfl⟩ := exists_shiftInfEmb w
  rw [lehmerFactorialNormInf_shiftInfEmb, lehmerFactorialNorm_eq_zero_iff]
  exact ⟨fun h ↦ by rw [h, map_one], fun h ↦ shiftInfEmb_injective n (h.trans (map_one _).symm)⟩

/-- Inversion symmetry of $\mathcal{LF}_2$ on $S_\infty$:
$\mathcal{LF}_2(w^{-1}) = \mathcal{LF}_2(w)$. -/
@[simp, grind =]
theorem lehmerFactorialNormInf_inv (w : SymmInf) :
    lehmerFactorialNormInf w⁻¹ = lehmerFactorialNormInf w := by
  obtain ⟨n, σ, rfl⟩ := exists_shiftInfEmb w
  rw [← map_inv, lehmerFactorialNormInf_shiftInfEmb, lehmerFactorialNormInf_shiftInfEmb,
    lehmerFactorialNorm_inv]

/-- Submultiplicativity (triangle inequality) of $\mathcal{LF}_2$ on $S_\infty$:
$\mathcal{LF}_2(uv) \le \mathcal{LF}_2(u) + \mathcal{LF}_2(v)$. -/
theorem lehmerFactorialNormInf_mul_le (u v : SymmInf) :
    lehmerFactorialNormInf (u * v) ≤ lehmerFactorialNormInf u + lehmerFactorialNormInf v := by
  obtain ⟨m, σ, rfl⟩ := exists_shiftInfEmb u
  obtain ⟨n, τ, rfl⟩ := exists_shiftInfEmb v
  rw [← shiftInfEmb_shiftTransition (le_max_left m n) σ,
    ← shiftInfEmb_shiftTransition (le_max_right m n) τ, ← map_mul,
    lehmerFactorialNormInf_shiftInfEmb, lehmerFactorialNormInf_shiftInfEmb,
    lehmerFactorialNormInf_shiftInfEmb]
  exact lehmerFactorialNorm_mul_le _ _

end NormOnSymmInf

section InfiniteReversedCode

/-- Reversed Lehmer code entries are invariant under `shiftTransition` at embedded indices. -/
theorem lehmerRevCode_shiftTransition_of_lt {m n : ℕ} (h : m ≤ n) (σ : Perm (Fin m))
    {i : ℕ} (hi : i < m) :
    lehmerRevCode (shiftTransition m n h σ) ⟨i, lt_of_lt_of_le hi h⟩ =
      lehmerRevCode σ ⟨i, hi⟩ := by
  induction n, h using Nat.le_induction with
  | base =>
    simp only [shiftTransition_self]
  | succ k hmk ih =>
    rw [shiftTransition_succ hmk]
    have hcast : (⟨i, lt_of_lt_of_le hi (Nat.le_succ_of_le hmk)⟩ : Fin (k + 1)) =
        (⟨i, lt_of_lt_of_le hi hmk⟩ : Fin k).castSucc := rfl
    rw [hcast, lehmerRevCode_lehmerShiftEmb_castSucc, ih]

/-- Reversed Lehmer code entries vanish at indices $\ge m$ after `shiftTransition`. -/
theorem lehmerRevCode_shiftTransition_of_ge {m n : ℕ} (h : m ≤ n) (σ : Perm (Fin m))
    {i : ℕ} (hi_ge : m ≤ i) (hi_lt : i < n) :
    lehmerRevCode (shiftTransition m n h σ) ⟨i, hi_lt⟩ = 0 := by
  induction n, h using Nat.le_induction with
  | base => omega
  | succ k hmk ih =>
    rw [shiftTransition_succ hmk]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi_lt) with hik | rfl
    · have hcast : (⟨i, hi_lt⟩ : Fin (k + 1)) = (⟨i, hik⟩ : Fin k).castSucc := rfl
      rw [hcast, lehmerRevCode_lehmerShiftEmb_castSucc, ih hik]
    · have hlast : (⟨i, hi_lt⟩ : Fin (i + 1)) = Fin.last i := rfl
      rw [hlast, lehmerRevCode_lehmerShiftEmb_last]

/-- The $i$-th reversed Lehmer code entry $k_i(w)$ of a finitary permutation $w \in S_\infty$
along the $(S_n, \iota_n)$ tower. -/
noncomputable def infRevCode (w : SymmInf) (i : ℕ) : ℕ :=
  let n := Classical.choose (exists_shiftInfEmb w)
  let σ := Classical.choose (Classical.choose_spec (exists_shiftInfEmb w))
  if h : i < n then lehmerRevCode σ ⟨i, h⟩ else 0

/-- Evaluation of `infRevCode` on `shiftInfEmb n σ`. -/
theorem infRevCode_shiftInfEmb (n : ℕ) (σ : Perm (Fin n)) (i : ℕ) :
    infRevCode (shiftInfEmb n σ) i = if h : i < n then lehmerRevCode σ ⟨i, h⟩ else 0 := by
  let hspec := Classical.choose_spec (Classical.choose_spec (exists_shiftInfEmb (shiftInfEmb n σ)))
  set n₀ := Classical.choose (exists_shiftInfEmb (shiftInfEmb n σ))
  set σ₀ := Classical.choose (Classical.choose_spec (exists_shiftInfEmb (shiftInfEmb n σ)))
  change (if h : i < n₀ then lehmerRevCode σ₀ ⟨i, h⟩ else 0) =
    if h : i < n then lehmerRevCode σ ⟨i, h⟩ else 0
  let k := max n₀ n
  have hshift : shiftTransition n₀ k (le_max_left _ _) σ₀ =
      shiftTransition n k (le_max_right _ _) σ := by
    apply shiftInfEmb_injective k
    rw [shiftInfEmb_shiftTransition, shiftInfEmb_shiftTransition, hspec]
  by_cases hin : i < n
  · rw [dite_eq_left hin]
    have hik : i < k := lt_of_lt_of_le hin (le_max_right _ _)
    have hright : lehmerRevCode (shiftTransition n k (le_max_right _ _) σ) ⟨i, hik⟩ =
        lehmerRevCode σ ⟨i, hin⟩ :=
      lehmerRevCode_shiftTransition_of_lt (le_max_right _ _) σ hin
    rw [← hright, ← hshift]
    by_cases hin₀ : i < n₀
    · rw [dite_eq_left hin₀, lehmerRevCode_shiftTransition_of_lt (le_max_left _ _) σ₀ hin₀]
    · rw [dite_eq_right hin₀,
        lehmerRevCode_shiftTransition_of_ge (le_max_left _ _) σ₀ (Nat.not_lt.mp hin₀) hik]
  · rw [dite_eq_right hin]
    by_cases hin₀ : i < n₀
    · rw [dite_eq_left hin₀]
      have hik : i < k := lt_of_lt_of_le hin₀ (le_max_left _ _)
      have hleft : lehmerRevCode (shiftTransition n₀ k (le_max_left _ _) σ₀) ⟨i, hik⟩ =
          lehmerRevCode σ₀ ⟨i, hin₀⟩ :=
        lehmerRevCode_shiftTransition_of_lt (le_max_left _ _) σ₀ hin₀
      rw [← hleft, hshift,
        lehmerRevCode_shiftTransition_of_ge (le_max_right _ _) σ (Nat.not_lt.mp hin) hik]
    · rw [dite_eq_right hin₀]

@[simp, grind =]
theorem infRevCode_one (i : ℕ) : infRevCode 1 i = 0 := by
  rw [← (shiftInfEmb 0).map_one, infRevCode_shiftInfEmb]
  simp

/-- Each reversed Lehmer code entry of $w \in S_\infty$ satisfies $k_i(w) \le i$. -/
theorem infRevCode_le (w : SymmInf) (i : ℕ) : infRevCode w i ≤ i := by
  obtain ⟨n, σ, rfl⟩ := exists_shiftInfEmb w
  rw [infRevCode_shiftInfEmb]
  split_ifs with hi
  · exact lehmerRevCode_le σ ⟨i, hi⟩
  · exact Nat.zero_le i

/-- Every $w \in S_\infty$ has finitely supported `infRevCode`. -/
theorem infRevCode_eventually_zero (w : SymmInf) : ∃ N : ℕ, ∀ i ≥ N, infRevCode w i = 0 := by
  obtain ⟨n, σ, rfl⟩ := exists_shiftInfEmb w
  refine ⟨n, fun i hi ↦ ?_⟩
  rw [infRevCode_shiftInfEmb, dite_eq_right (Nat.not_lt.mpr hi)]

/-- `infRevCode` is injective on `SymmInf`. -/
theorem infRevCode_injective : Function.Injective infRevCode := by
  intro u v huv
  obtain ⟨m, σ, rfl⟩ := exists_shiftInfEmb u
  obtain ⟨n, τ, rfl⟩ := exists_shiftInfEmb v
  rw [← shiftInfEmb_shiftTransition (le_max_left m n) σ,
    ← shiftInfEmb_shiftTransition (le_max_right m n) τ] at huv ⊢
  congr 1
  apply lehmerRevCode_injective
  ext ⟨i, hi⟩
  have h1 := congrFun huv i
  rw [infRevCode_shiftInfEmb, infRevCode_shiftInfEmb, dite_eq_left hi, dite_eq_left hi] at h1
  exact h1

/-- Surjectivity onto finitely supported sub-diagonal sequences: any $k : \mathbb{N} \to \mathbb{N}$
with $k(i) \le i$ and $k(i) = 0$ for $i \ge N$ is `infRevCode w` for a unique $w \in S_\infty$. -/
theorem exists_infRevCode_eq {k : ℕ → ℕ} (hk_le : ∀ i : ℕ, k i ≤ i)
    {N : ℕ} (hk_zero : ∀ i ≥ N, k i = 0) :
    ∃ w : SymmInf, infRevCode w = k := by
  let c : Fin N → ℕ := fun j ↦ k j.rev.val
  have hc : ∀ j : Fin N, c j < N - j.val := fun j ↦ by
    dsimp only [c]
    have hle := hk_le j.rev.val
    rw [Fin.val_rev] at hle ⊢
    omega
  let σ : Perm (Fin N) := (Equiv.Perm.lehmerCodeEquiv N).symm ⟨c, hc⟩
  refine ⟨shiftInfEmb N σ, funext fun i ↦ ?_⟩
  rw [infRevCode_shiftInfEmb]
  split_ifs with hi
  · rw [lehmerRevCode_def, Equiv.Perm.lehmerCode_lehmerCodeEquiv_symm]
    change k (⟨i, hi⟩ : Fin N).rev.rev.val = k i
    rw [Fin.rev_rev]
  · exact (hk_zero i (Nat.not_lt.mp hi)).symm

/-- Finite-sum formula for $\mathcal{LF}_2(w)$ on $S_\infty$ above any support bound $N$. -/
theorem lehmerFactorialNormInf_eq_sum_range {w : SymmInf} {N : ℕ}
    (hN : ∀ i ≥ N, infRevCode w i = 0) :
    lehmerFactorialNormInf w = ∑ i ∈ Finset.range N, (2 ^ i - 2 ^ (i - infRevCode w i)) := by
  obtain ⟨n, σ, rfl⟩ := exists_shiftInfEmb w
  let M := max N n
  have h1 :
      (∑ i ∈ Finset.range N, (2 ^ i - 2 ^ (i - infRevCode (shiftInfEmb n σ) i))) =
        ∑ i ∈ Finset.range M, (2 ^ i - 2 ^ (i - infRevCode (shiftInfEmb n σ) i)) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hni ↦ ?_
    rw [Finset.mem_range] at hni
    rw [hN i (Nat.not_lt.mp hni), Nat.sub_zero, Nat.sub_self]
  have h2 :
      (∑ i ∈ Finset.range n, (2 ^ i - 2 ^ (i - infRevCode (shiftInfEmb n σ) i))) =
        ∑ i ∈ Finset.range M, (2 ^ i - 2 ^ (i - infRevCode (shiftInfEmb n σ) i)) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hni ↦ ?_
    rw [Finset.mem_range] at hni
    rw [infRevCode_shiftInfEmb, dite_eq_right hni, Nat.sub_zero, Nat.sub_self]
  rw [h1, ← h2, lehmerFactorialNormInf_shiftInfEmb, lehmerFactorialNorm_def]
  refine Finset.sum_bij (fun i _ ↦ i.val)
    (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun b hb ↦ ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
    fun i _ ↦ ?_
  rw [infRevCode_shiftInfEmb, dite_eq_left i.isLt]

end InfiniteReversedCode

end Papers.arxiv_2111_03951
