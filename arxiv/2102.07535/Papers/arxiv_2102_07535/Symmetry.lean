module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Avis, Sergio Hernández-Cuenca, "On
   the foundations and extremal structure of the holographic entropy cone", arXiv:2102.07535,
   https://arxiv.org/abs/2102.07535, DOI: https://doi.org/10.1016/j.dam.2022.11.016. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07535.Defs
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Symmetries, Projections, and Zero-Lifting for the Holographic Entropy Cone

Basic structural maps on the holographic entropy cone $H_n$ and bounded realizability cones
$H_{N, n}$ from Sections 2.1, 3.2, and 4.2 of Avis and Hernández-Cuenca (2021)
(`arXiv:2102.07535`):
- Graph-size monotonicity `isRealizableIn_mono` and `hecBoundCone_mono` ($H_{N,n} \subseteq
  H_{N',n}$ for $N \le N'$).
- Vertex contraction weights `contractWeight` and `cutWeight_contractWeight`.
- Zero-lifting of $S$-vectors `zeroLiftSVec : SVec n →ₗ[ℝ] SVec (n + 1)` and coordinate
  projection `projSVec : SVec (n + 1) →ₗ[ℝ] SVec n`, proving `H_n` is a linear projection of
  `H_{n+1}` (used in Proposition 5 and Theorem 5).
- Extended terminal symmetry $Sym_{n+1}$ (`extSymTermSet`, `extSymAction : SVec n ≃ₗ[ℝ] SVec n`),
  proving invariance of `IsRealizableIn`, `hecBoundCone`, and `hecCone`.
-/

public section

namespace Papers.arxiv_2102_07535

open scoped BigOperators

/-! ### Graph-size monotonicity ($H_{N,n} \subseteq H_{N',n}$) and edge contractions -/

/-- Contracting a general vertex map $g : \mathrm{Fin}\, N \to \mathrm{Fin}\, M$: combine
parallel edges by summing weights and drop loops. -/
def contractWeight {N M : ℕ} (g : Fin N → Fin M) (w : Weight N) : Weight M := fun e ↦
  ∑ e₀ : Edge N, if Sym2.map g e₀.1 = e.1 then w e₀ else 0

/-- `contractWeight` preserves nonnegativity. -/
theorem contractWeight_nonneg {N M : ℕ} (g : Fin N → Fin M) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (e : Edge M) : 0 ≤ contractWeight g w e :=
  Finset.sum_nonneg fun e₀ _ ↦ by split_ifs <;> first | exact hw e₀ | exact le_refl 0

/-- Cut weights in a contracted graph equal the cut weights of the preimage cut in the
original graph. -/
theorem cutWeight_contractWeight {N M : ℕ} (g : Fin N → Fin M) (w : Weight N)
    (W : Finset (Fin M)) :
    cutWeight (contractWeight g w) W =
      cutWeight w (Finset.univ.filter fun v : Fin N ↦ g v ∈ W) := by
  classical
  rw [cutWeight_eq_sum_indicator, cutWeight_eq_sum_indicator]
  trans ∑ e : Edge M, ∑ e₀ : Edge N,
      if crossesCut W e ∧ Sym2.map g e₀.1 = e.1 then w e₀ else 0
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    unfold contractWeight
    by_cases hc : crossesCut W e <;> simp [hc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
  by_cases hd : (Sym2.map g e₀.1).IsDiag
  · have hzero :
        (∑ e : Edge M, if crossesCut W e ∧ Sym2.map g e₀.1 = e.1 then w e₀ else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hne : Sym2.map g e₀.1 ≠ e.1 := fun heq ↦ e.2 (heq ▸ hd)
      simp [hne]
    have hnc : ¬ crossesCut (Finset.univ.filter fun v : Fin N ↦ g v ∈ W) e₀ := by
      rcases e₀ with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ a b =>
        change (s(g a, g b) : Sym2 (Fin M)).IsDiag at hd
        rw [Sym2.mk_isDiag_iff] at hd
        rw [crossesCut_mk]
        simp [hd]
    simp [hzero, hnc]
  · let e' : Edge M := ⟨Sym2.map g e₀.1, hd⟩
    have hsum : (∑ e : Edge M, if crossesCut W e ∧ Sym2.map g e₀.1 = e.1 then w e₀ else 0) =
        if crossesCut W e' then w e₀ else 0 := by
      rw [Finset.sum_eq_single e']
      · simp [e']
      · intro e _ hne
        have : Sym2.map g e₀.1 ≠ e.1 := fun h ↦ hne (Subtype.ext h.symm)
        simp [this]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum]
    have hcross : crossesCut W e' ↔ crossesCut (Finset.univ.filter fun v ↦ g v ∈ W) e₀ := by
      rcases e₀ with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ a b =>
        have hnd' : ¬ (s(g a, g b) : Sym2 (Fin M)).IsDiag := hd
        have he' : e' = ⟨s(g a, g b), hnd'⟩ := rfl
        rw [he', crossesCut_mk, crossesCut_mk]
        simp
    simp [hcross]

private def embedVerts {n N₁ N₂ : ℕ} (h₁ : n < N₁) (h₁₂ : N₁ ≤ N₂) (v : Fin N₁) : Fin N₂ :=
  if hv : v.1 = N₁ - 1 then ⟨N₂ - 1, by omega⟩ else ⟨v.1, by omega⟩

private lemma embedVerts_val {n N₁ N₂ : ℕ} (h₁ : n < N₁) (h₁₂ : N₁ ≤ N₂) (v : Fin N₁) :
    (embedVerts h₁ h₁₂ v).1 = if v.1 = N₁ - 1 then N₂ - 1 else v.1 := by
  unfold embedVerts
  split_ifs <;> rfl

private lemma embedVerts_injective {n N₁ N₂ : ℕ} (h₁ : n < N₁) (h₁₂ : N₁ ≤ N₂) :
    Function.Injective (embedVerts h₁ h₁₂) := by
  intro u v huv
  have hval := congrArg Fin.val huv
  rw [embedVerts_val, embedVerts_val] at hval
  split_ifs at hval <;> (apply Fin.ext; omega)

/-- Adding isolated bulk vertices preserves realizability: if $S$ is realizable in $K_{N_1}$
and $N_1 \le N_2$, then $S$ is realizable in $K_{N_2}$. -/
theorem isRealizableIn_mono {n N₁ N₂ : ℕ} (h₁ : n < N₁) (h₁₂ : N₁ ≤ N₂) {S : SVec n}
    (hS : IsRealizableIn h₁ S) : IsRealizableIn (by omega : n < N₂) S := by
  obtain ⟨w, hwp⟩ := (isRealizableIn_iff h₁ S).mp hS
  obtain ⟨hw, rfl⟩ := (isValidPair_iff h₁ S w).mp hwp
  rw [isRealizableIn_iff]
  let f := embedVerts h₁ h₁₂
  have hf : Function.Injective f := embedVerts_injective h₁ h₁₂
  refine ⟨contractWeight f w, (isValidPair_iff _ _ _).mpr ⟨contractWeight_nonneg f hw, ?_⟩⟩
  ext I
  simp only [sVecOfWeight_apply]
  apply le_antisymm
  · rw [le_minCutWeight_iff]
    intro W hW
    rw [cutWeight_contractWeight f w W]
    refine minCutWeight_le h₁ w ⟨?_, fun i ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hs : f (sinkVert (by omega)) = sinkVert (by omega) := by
        apply Fin.ext
        rw [embedVerts_val, sinkVert_val, sinkVert_val]
        simp
      rw [hs]; exact hW.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ht : f (termVert h₁ i) = termVert (by omega) i := by
        apply Fin.ext
        rw [embedVerts_val, termVert_val, termVert_val]
        have hne : i.1 ≠ N₁ - 1 := by omega
        simp [hne]
      rw [ht]; exact hW.2 i
  · obtain ⟨W₁, hW₁, hWeq⟩ := exists_cut_eq_minCutWeight h₁ w I
    have hpull : (Finset.univ.filter fun v : Fin N₁ ↦ f v ∈ W₁.image f) = W₁ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ hf heq ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
    have hW : IsCutFor (by omega : n < N₂) I (W₁.image f) := by
      refine ⟨?_, fun i ↦ ?_⟩
      · simp only [Finset.mem_image, not_exists, not_and]
        intro u hu heq
        have hval := congrArg Fin.val heq
        rw [embedVerts_val, sinkVert_val] at hval
        split_ifs at hval with hu1
        · have huS : u = sinkVert (by omega) := Fin.ext (by simp [hu1])
          exact hW₁.1 (huS ▸ hu)
        · omega
      · have ht : f (termVert h₁ i) = termVert (by omega) i := by
          apply Fin.ext
          rw [embedVerts_val, termVert_val, termVert_val]
          have hne : i.1 ≠ N₁ - 1 := by omega
          simp [hne]
        rw [← ht, Finset.mem_image]
        exact ⟨fun ⟨u, hu, heq⟩ ↦ (hW₁.2 i).mp (hf heq ▸ hu),
          fun hi ↦ ⟨termVert h₁ i, (hW₁.2 i).mpr hi, rfl⟩⟩
    calc minCutWeight (by omega : n < N₂) (contractWeight f w) I
        ≤ cutWeight (contractWeight f w) (W₁.image f) := minCutWeight_le _ _ hW
      _ = cutWeight w W₁ := by rw [cutWeight_contractWeight f w, hpull]
      _ = minCutWeight h₁ w I := hWeq

/-- Monotonicity of bounded realizability cones: $H_{N_1, n} \subseteq H_{N_2, n}$ for
$N_1 \le N_2$. -/
theorem hecBoundCone_mono {n N₁ N₂ : ℕ} (h₁ : n < N₁) (h₁₂ : N₁ ≤ N₂) :
    hecBoundCone h₁ ≤ hecBoundCone (by omega : n < N₂) := by
  rw [hecBoundCone_def, Submodule.span_le]
  intro S hS
  exact mem_hecBoundCone_of_isRealizableIn (isRealizableIn_mono h₁ h₁₂ hS)

/-! ### Zero-lifting and coordinate projection of $S$-vectors -/

/-- Embed a terminal subset of $[n]$ into $[n+1]$ via `Fin.castSucc`. -/
def liftTermSet {n : ℕ} (I : TermSet n) : TermSet (n + 1) :=
  ⟨I.1.map Fin.castSuccEmb, I.2.map⟩

/-- Underlying finset of `liftTermSet`. -/
@[simp] theorem liftTermSet_val {n : ℕ} (I : TermSet n) :
    (liftTermSet I).1 = I.1.map Fin.castSuccEmb := by rfl

/-- Restrict a subset of $[n+1]$ to $[n]$ by dropping the last terminal `Fin.last n`. -/
def dropLastFinset {n : ℕ} (J : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ J

/-- Membership in `dropLastFinset`. -/
@[simp] theorem mem_dropLastFinset {n : ℕ} (J : Finset (Fin (n + 1))) (i : Fin n) :
    i ∈ dropLastFinset J ↔ i.castSucc ∈ J := by
  simp [dropLastFinset]

/-- Zero-lifting linear map `zeroLiftSVec : SVec n →ₗ[ℝ] SVec (n + 1)` (equation (3.6a)):
$S'_{\{n+1\}} = 0$ and $S'_{I \cup \{n+1\}} = S'_I = S_I$ for $\varnothing \ne I \subseteq [n]$. -/
def zeroLiftSVec {n : ℕ} : SVec n →ₗ[ℝ] SVec (n + 1) where
  toFun S J :=
    if h : (dropLastFinset J.1).Nonempty then S ⟨dropLastFinset J.1, h⟩ else 0
  map_add' S₁ S₂ := by
    ext J; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c S := by
    ext J; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- Formula for `zeroLiftSVec` on a subset $J \subseteq [n+1]$. -/
theorem zeroLiftSVec_apply {n : ℕ} (S : SVec n) (J : TermSet (n + 1)) :
    zeroLiftSVec S J =
      if h : (dropLastFinset J.1).Nonempty then S ⟨dropLastFinset J.1, h⟩ else 0 := by rfl

/-- `zeroLiftSVec S` vanishes on the singleton $\{n+1\}$. -/
@[simp] theorem zeroLiftSVec_singleton_last {n : ℕ} (S : SVec n) :
    zeroLiftSVec S ⟨{Fin.last n}, Finset.singleton_nonempty _⟩ = 0 := by
  rw [zeroLiftSVec_apply]
  have hemp : ¬ (dropLastFinset ({Fin.last n} : Finset (Fin (n + 1)))).Nonempty := by
    rintro ⟨i, hi⟩
    rw [mem_dropLastFinset, Finset.mem_singleton] at hi
    exact Fin.castSucc_ne_last i hi
  simp [hemp]

/-- `zeroLiftSVec S` agrees with `S` on subsets $I \subseteq [n]$. -/
@[simp] theorem zeroLiftSVec_liftTermSet {n : ℕ} (S : SVec n) (I : TermSet n) :
    zeroLiftSVec S (liftTermSet I) = S I := by
  rw [zeroLiftSVec_apply]
  have heq : dropLastFinset (liftTermSet I).1 = I.1 := by
    ext i
    simp [Finset.mem_map]
  have hne : (dropLastFinset (liftTermSet I).1).Nonempty := heq.symm ▸ I.2
  simp only [hne, ↓reduceDIte]
  congr 1
  exact Subtype.ext heq

/-- `zeroLiftSVec S` agrees with `S` on $I \cup \{n+1\}$ for $\varnothing \ne I \subseteq [n]$. -/
theorem zeroLiftSVec_insert_last {n : ℕ} (S : SVec n) (I : TermSet n) :
    zeroLiftSVec S ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩ = S I := by
  rw [zeroLiftSVec_apply]
  have heq : dropLastFinset (insert (Fin.last n) (liftTermSet I).1) = I.1 := by
    ext i
    simp [Finset.mem_insert, Finset.mem_map, Fin.castSucc_ne_last]
  have hne : (dropLastFinset (insert (Fin.last n) (liftTermSet I).1)).Nonempty := heq.symm ▸ I.2
  simp only [hne, ↓reduceDIte]
  congr 1
  exact Subtype.ext heq

/-- Coordinate projection `projSVec : SVec (n + 1) →ₗ[ℝ] SVec n` restricting $S'$ to subsets
$\varnothing \ne I \subseteq [n]$. -/
def projSVec {n : ℕ} : SVec (n + 1) →ₗ[ℝ] SVec n where
  toFun S' I := S' (liftTermSet I)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `projSVec`. -/
@[simp] theorem projSVec_apply {n : ℕ} (S' : SVec (n + 1)) (I : TermSet n) :
    projSVec S' I = S' (liftTermSet I) := by rfl

/-- `projSVec` is a left inverse to `zeroLiftSVec`. -/
@[simp] theorem projSVec_zeroLiftSVec {n : ℕ} (S : SVec n) :
    projSVec (zeroLiftSVec S) = S := by
  ext I
  simp

private def addTermEmb {n N : ℕ} (v : Fin N) : Fin (N + 1) :=
  if v.1 < n then ⟨v.1, by omega⟩ else ⟨v.1 + 1, by omega⟩

private lemma addTermEmb_val {n N : ℕ} (v : Fin N) :
    (addTermEmb (n := n) v).1 = if v.1 < n then v.1 else v.1 + 1 := by
  unfold addTermEmb; split_ifs <;> rfl

private lemma addTermEmb_injective {n N : ℕ} :
    Function.Injective (addTermEmb (n := n) (N := N)) := by
  intro u v huv
  have hval := congrArg Fin.val huv
  rw [addTermEmb_val, addTermEmb_val] at hval
  split_ifs at hval <;> (apply Fin.ext; omega)

/-- Zero-lifting preserves realizability: if $S$ is realizable in $K_N$, then `zeroLiftSVec S`
is realizable in $K_{N+1}$ (with the new terminal $n+1$ having all zero-weight edges). -/
theorem zeroLiftSVec_isRealizableIn {n N : ℕ} (h : n < N) {S : SVec n}
    (hS : IsRealizableIn h S) : IsRealizableIn (by omega : n + 1 < N + 1) (zeroLiftSVec S) := by
  obtain ⟨w, hwp⟩ := (isRealizableIn_iff h S).mp hS
  obtain ⟨hw, rfl⟩ := (isValidPair_iff h S w).mp hwp
  rw [isRealizableIn_iff]
  let f := addTermEmb (n := n) (N := N)
  have hf : Function.Injective f := addTermEmb_injective
  have hN1 : n + 1 < N + 1 := by omega
  refine ⟨contractWeight f w, (isValidPair_iff _ _ _).mpr ⟨contractWeight_nonneg f hw, ?_⟩⟩
  ext J
  rw [zeroLiftSVec_apply, sVecOfWeight_apply]
  by_cases hJ : (dropLastFinset J.1).Nonempty
  · simp only [hJ, ↓reduceDIte, sVecOfWeight_apply]
    let I : TermSet n := ⟨dropLastFinset J.1, hJ⟩
    apply le_antisymm
    · rw [le_minCutWeight_iff]
      intro W hW
      rw [cutWeight_contractWeight f w W]
      refine minCutWeight_le h w ⟨?_, fun i ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hs : f (sinkVert (by omega)) = sinkVert (by omega) := by
          apply Fin.ext
          rw [addTermEmb_val, sinkVert_val, sinkVert_val]
          have hlt : ¬ (N - 1 < n) := by omega
          simp [hlt]; omega
        rw [hs]; exact hW.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ht : f (termVert h i) = termVert hN1 i.castSucc := by
          apply Fin.ext
          rw [addTermEmb_val, termVert_val, termVert_val]
          simp [i.2]
        rw [ht, hW.2 i.castSucc]
        exact (mem_dropLastFinset J.1 i).symm
    · obtain ⟨W₀, hW₀, hWeq⟩ := exists_cut_eq_minCutWeight h w I
      let W : Finset (Fin (N + 1)) :=
        if Fin.last n ∈ J.1 then insert (termVert hN1 (Fin.last n)) (W₀.image f)
        else W₀.image f
      have hnotrange : ∀ v : Fin N, f v ≠ termVert hN1 (Fin.last n) := by
        intro v hv
        have hval := congrArg Fin.val hv
        rw [addTermEmb_val, termVert_val] at hval
        simp only [Fin.val_last] at hval
        split_ifs at hval <;> omega
      have hpull : (Finset.univ.filter fun v : Fin N ↦ f v ∈ W) = W₀ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, W]
        split_ifs
        · simp only [Finset.mem_insert, Finset.mem_image, hnotrange v, false_or]
          exact ⟨fun ⟨u, hu, heq⟩ ↦ hf heq ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
        · simp only [Finset.mem_image]
          exact ⟨fun ⟨u, hu, heq⟩ ↦ hf heq ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
      have hW : IsCutFor hN1 J W := by
        refine ⟨?_, fun i ↦ ?_⟩
        · have hsnot : sinkVert (by omega) ∉ W₀.image f := by
            simp only [Finset.mem_image, not_exists, not_and]
            intro u hu heq
            have hval := congrArg Fin.val heq
            rw [addTermEmb_val, sinkVert_val] at hval
            split_ifs at hval
            · omega
            · have huS : u = sinkVert (by omega) := Fin.ext (by simp; omega)
              exact hW₀.1 (huS ▸ hu)
          simp only [W]
          split_ifs
          · simp [Finset.mem_insert, (termVert_ne_sinkVert hN1 (Fin.last n)).symm, hsnot]
          · exact hsnot
        · by_cases hi : i.1 < n
          · let i₀ : Fin n := ⟨i.1, hi⟩
            have hi_eq : i = i₀.castSucc := Fin.ext rfl
            have ht : f (termVert h i₀) = termVert hN1 i := by
              apply Fin.ext
              rw [addTermEmb_val, termVert_val, termVert_val]
              simp [i₀, hi]
            have hne_last : termVert hN1 i ≠ termVert hN1 (Fin.last n) := by
              intro heq
              have := congrArg Fin.val heq
              simp only [termVert_val, Fin.val_last] at this
              omega
            have hmemW : termVert hN1 i ∈ W ↔ termVert h i₀ ∈ W₀ := by
              simp only [W]
              split_ifs
              · rw [Finset.mem_insert, or_iff_right hne_last, ← ht, Finset.mem_image]
                exact ⟨fun ⟨u, hu, heq⟩ ↦ hf heq ▸ hu, fun h0 ↦ ⟨_, h0, rfl⟩⟩
              · rw [← ht, Finset.mem_image]
                exact ⟨fun ⟨u, hu, heq⟩ ↦ hf heq ▸ hu, fun h0 ↦ ⟨_, h0, rfl⟩⟩
            rw [hmemW, hW₀.2 i₀]
            change i₀ ∈ dropLastFinset J.1 ↔ i ∈ J.1
            rw [mem_dropLastFinset, ← hi_eq]
          · have hi_last : i = Fin.last n := Fin.ext (by simp; omega)
            rw [hi_last]
            simp only [W]
            by_cases hlast : Fin.last n ∈ J.1
            · simp [hlast]
            · simp only [hlast, ↓reduceIte, iff_false, Finset.mem_image, not_exists, not_and]
              intro u _ heq
              exact hnotrange u heq
      calc minCutWeight hN1 (contractWeight f w) J
          ≤ cutWeight (contractWeight f w) W := minCutWeight_le hN1 _ hW
        _ = cutWeight w W₀ := by rw [cutWeight_contractWeight f w, hpull]
        _ = minCutWeight h w I := hWeq
  · simp only [hJ, ↓reduceDIte]
    have hJeq : J.1 = {Fin.last n} := by
      ext i
      simp only [Finset.mem_singleton]
      constructor
      · intro hi
        by_contra hne
        have hlt : i.1 < n := by
          have := i.2
          have : i.1 ≠ n := fun h' ↦ hne (Fin.ext h')
          omega
        exact hJ ⟨⟨i.1, hlt⟩, (mem_dropLastFinset J.1 ⟨i.1, hlt⟩).mpr (by simpa using hi)⟩
      · intro heq
        rcases J.2 with ⟨x, hx⟩
        by_cases hxn : x = Fin.last n
        · rwa [heq, ← hxn]
        · have hlt : x.1 < n := by
            have := x.2
            have : x.1 ≠ n := fun h' ↦ hxn (Fin.ext h')
            omega
          exact False.elim
            (hJ ⟨⟨x.1, hlt⟩, (mem_dropLastFinset J.1 ⟨x.1, hlt⟩).mpr (by simpa using hx)⟩)
    apply le_antisymm
    · exact minCutWeight_nonneg hN1 (contractWeight_nonneg f hw) J
    · let W : Finset (Fin (N + 1)) := {termVert hN1 (Fin.last n)}
      have hW : IsCutFor hN1 J W := by
        refine ⟨?_, fun i ↦ ?_⟩
        · simp [W, (termVert_ne_sinkVert hN1 (Fin.last n)).symm]
        · rw [hJeq]
          simp only [W, Finset.mem_singleton]
          exact ⟨fun heq ↦ termVert_injective hN1 heq, fun heq ↦ congrArg _ heq⟩
      have hpull : (Finset.univ.filter fun v : Fin N ↦ f v ∈ W) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        intro hv
        have hval := congrArg Fin.val hv
        rw [addTermEmb_val, termVert_val] at hval
        simp only [Fin.val_last] at hval
        split_ifs at hval <;> omega
      calc minCutWeight hN1 (contractWeight f w) J
          ≤ cutWeight (contractWeight f w) W := minCutWeight_le hN1 _ hW
        _ = cutWeight w ∅ := by rw [cutWeight_contractWeight f w, hpull]
        _ = 0 := cutWeight_empty w

/-- Zero-lifting preserves membership in $H_n$: `zeroLiftSVec S ∈ hecCone (n + 1)` for
`S ∈ hecCone n`. -/
theorem zeroLiftSVec_mem_hecCone {n : ℕ} {S : SVec n} (hS : S ∈ hecCone n) :
    zeroLiftSVec S ∈ hecCone (n + 1) := by
  rw [mem_hecCone_iff] at hS ⊢
  rcases hS with ⟨N, h, hR⟩
  exact ⟨N + 1, by omega, zeroLiftSVec_isRealizableIn h hR⟩

private def contractLastMap {n N : ℕ} (h : n + 1 < N) (v : Fin N) : Fin (N - 1) :=
  if hv : v.1 < n then ⟨v.1, by omega⟩
  else if hv' : v.1 = n then ⟨N - 2, by omega⟩
  else if hv'' : v.1 = N - 1 then ⟨N - 2, by omega⟩
  else ⟨v.1 - 1, by omega⟩

private lemma contractLastMap_val {n N : ℕ} (h : n + 1 < N) (v : Fin N) :
    (contractLastMap h v).1 =
      if v.1 < n then v.1
      else if v.1 = n then N - 2
      else if v.1 = N - 1 then N - 2
      else v.1 - 1 := by
  unfold contractLastMap; split_ifs <;> rfl

/-- Coordinate projection preserves realizability by contracting terminal $n+1$ into the sink:
if $S'$ is realizable in $K_N$ ($n+1 < N$), then `projSVec S'` is realizable in $K_{N-1}$. -/
theorem projSVec_isRealizableIn {n N : ℕ} (h : n + 1 < N) {S' : SVec (n + 1)}
    (hS' : IsRealizableIn h S') : IsRealizableIn (by omega : n < N - 1) (projSVec S') := by
  obtain ⟨w, hwp⟩ := (isRealizableIn_iff h S').mp hS'
  obtain ⟨hw, rfl⟩ := (isValidPair_iff h S' w).mp hwp
  rw [isRealizableIn_iff]
  let g := contractLastMap h
  have hN' : n < N - 1 := by omega
  refine ⟨contractWeight g w, (isValidPair_iff _ _ _).mpr ⟨contractWeight_nonneg g hw, ?_⟩⟩
  ext I
  simp only [projSVec_apply, sVecOfWeight_apply]
  apply le_antisymm
  · rw [le_minCutWeight_iff]
    intro W hW
    rw [cutWeight_contractWeight g w W]
    refine minCutWeight_le h w ⟨?_, fun i ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hs : g (sinkVert (by omega)) = sinkVert (by omega) := by
        apply Fin.ext
        rw [contractLastMap_val, sinkVert_val, sinkVert_val]
        have h1 : ¬ (N - 1 < n) := by omega
        have h2 : N - 1 ≠ n := by omega
        simp [h1, h2]
        omega
      rw [hs]; exact hW.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i.1 < n
      · let i₀ : Fin n := ⟨i.1, hi⟩
        have ht : g (termVert h i) = termVert hN' i₀ := by
          apply Fin.ext
          rw [contractLastMap_val, termVert_val, termVert_val]
          simp [hi, i₀]
        rw [ht, hW.2 i₀]
        simp only [liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply]
        exact ⟨fun h0 ↦ ⟨i₀, h0, Fin.ext rfl⟩,
          fun ⟨j, hj, heq⟩ ↦
            (Fin.ext (by simpa [i₀] using congrArg Fin.val heq) : j = i₀) ▸ hj⟩
      · have hi_eq : i.1 = n := by omega
        have hs : g (termVert h i) = sinkVert (by omega) := by
          apply Fin.ext
          rw [contractLastMap_val, termVert_val, sinkVert_val]
          simp [hi_eq]
          omega
        rw [hs]
        refine ⟨fun hmem ↦ False.elim (hW.1 hmem), fun hmem ↦ ?_⟩
        simp only [liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply] at hmem
        rcases hmem with ⟨j, _, heq⟩
        have := congrArg Fin.val heq
        simp only [Fin.val_castSucc] at this
        omega
  · obtain ⟨W₀, hW₀, hWeq⟩ := exists_cut_eq_minCutWeight h w (liftTermSet I)
    let W : Finset (Fin (N - 1)) := W₀.image g
    have hlast_not : termVert h (Fin.last n) ∉ W₀ := by
      rw [hW₀.2 (Fin.last n)]
      simp only [liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro j _ heq
      exact Fin.castSucc_ne_last j heq
    have hpull : (Finset.univ.filter fun v : Fin N ↦ g v ∈ W) = W₀ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, heq⟩
        have hval := congrArg Fin.val heq
        rw [contractLastMap_val, contractLastMap_val] at hval
        split_ifs at hval
        all_goals
          first
          | exact (Fin.ext hval : u = v) ▸ hu
          | exact (Fin.ext (by omega) : u = v) ▸ hu
          | exact False.elim (hlast_not
              ((Fin.ext (by rw [termVert_val, Fin.val_last]; omega) :
                u = termVert h (Fin.last n)) ▸ hu))
          | exact False.elim (hW₀.1
              ((Fin.ext (by rw [sinkVert_val]; omega) : u = sinkVert (by omega)) ▸ hu))
      · intro hv; exact ⟨v, hv, rfl⟩
    have hW : IsCutFor hN' I W := by
      refine ⟨?_, fun i ↦ ?_⟩
      · simp only [W, Finset.mem_image, not_exists, not_and]
        intro u hu heq
        have hval := congrArg Fin.val heq
        rw [contractLastMap_val, sinkVert_val] at hval
        split_ifs at hval with hu1 hu2 hu3
        · omega
        · exact hlast_not ((Fin.ext (by simp [hu2]) : u = termVert h (Fin.last n)) ▸ hu)
        · exact hW₀.1 ((Fin.ext (by simp [hu3]) : u = sinkVert (by omega)) ▸ hu)
        · omega
      · have ht : g (termVert h i.castSucc) = termVert hN' i := by
          apply Fin.ext
          rw [contractLastMap_val, termVert_val, termVert_val]
          simp [i.2]
        constructor
        · intro hmem
          have hv : termVert h i.castSucc ∈ Finset.univ.filter (fun v ↦ g v ∈ W) := by
            simp [ht, hmem]
          rw [hpull, hW₀.2 i.castSucc] at hv
          simpa [liftTermSet_val, Finset.mem_map] using hv
        · intro hiI
          exact Finset.mem_image.mpr ⟨termVert h i.castSucc,
            (hW₀.2 i.castSucc).mpr (by simpa [liftTermSet_val, Finset.mem_map] using hiI), ht⟩
    calc minCutWeight hN' (contractWeight g w) I
        ≤ cutWeight (contractWeight g w) W := minCutWeight_le hN' _ hW
      _ = cutWeight w W₀ := by rw [cutWeight_contractWeight g w, hpull]
      _ = minCutWeight h w (liftTermSet I) := hWeq

/-- Coordinate projection maps $H_{n+1}$ into $H_n$. -/
theorem projSVec_mem_hecCone {n : ℕ} {S' : SVec (n + 1)} (hS' : S' ∈ hecCone (n + 1)) :
    projSVec S' ∈ hecCone n := by
  rw [mem_hecCone_iff] at hS' ⊢
  rcases hS' with ⟨N, h, hR⟩
  exact ⟨N - 1, by omega, projSVec_isRealizableIn h hR⟩

/-- $H_n$ is the image of $H_{n+1}$ under the coordinate projection `projSVec`. -/
theorem hecCone_eq_map_projSVec (n : ℕ) :
    hecCone n = (hecCone (n + 1)).map projSVec := by
  ext S
  change S ∈ hecCone n ↔ ∃ S' ∈ hecCone (n + 1), projSVec S' = S
  constructor
  · intro hS
    exact ⟨zeroLiftSVec S, zeroLiftSVec_mem_hecCone hS, projSVec_zeroLiftSVec S⟩
  · rintro ⟨S', hS', rfl⟩
    exact projSVec_mem_hecCone hS'

/-! ### Extended terminal symmetry $Sym_{n+1}$ (Section 2.1) -/

/-- Canonical representative in `TermSet n` of a proper non-empty subset $A \subsetneq [n; N]$:
if the sink `Fin.last n` is not in $A$, return $A \cap [n]$; otherwise return $[n] \setminus A$. -/
def canonExtSubset {n : ℕ} (A : Finset (Fin (n + 1))) (hne : A.Nonempty)
    (hproper : A ≠ Finset.univ) : TermSet n :=
  if hlast : Fin.last n ∈ A then
    ⟨Finset.univ.filter fun i : Fin n ↦ i.castSucc ∉ A, by
      by_contra hemp
      apply hproper
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_cases hx : x.1 < n
      · by_contra hnx
        exact hemp ⟨⟨x.1, hx⟩, by simpa using hnx⟩
      · have hxlast : x = Fin.last n := Fin.ext (by simp; omega)
        rwa [hxlast]⟩
  else
    ⟨Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ A, by
      rcases hne with ⟨x, hx⟩
      have hxne : x ≠ Fin.last n := fun heq ↦ hlast (heq ▸ hx)
      have hlt : x.1 < n := by
        have := x.2
        have : x.1 ≠ n := fun h' ↦ hxne (Fin.ext h')
        omega
      exact ⟨⟨x.1, hlt⟩, by simpa using hx⟩⟩

/-- Action of a permutation $\sigma \in Sym_{n+1}$ on `TermSet n`, identifying
$S_{[n;N] \setminus A} = S_A$. -/
def extSymTermSetFun {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (I : TermSet n) : TermSet n :=
  canonExtSubset ((liftTermSet I).1.map σ.toEmbedding)
    (by exact (liftTermSet I).2.map)
    (by
      intro hall
      have hcard := congrArg Finset.card hall
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, liftTermSet_val,
        Finset.card_map] at hcard
      have hle : I.1.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ I.1
      omega)

private lemma mem_extSymTermSetFun_iff {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (I : TermSet n)
    (i : Fin n) :
    i ∈ (extSymTermSetFun σ I).1 ↔
      ((σ.symm (Fin.last n) ∈ (liftTermSet I).1) ≠ (σ.symm i.castSucc ∈ (liftTermSet I).1)) := by
  unfold extSymTermSetFun canonExtSubset
  have hmem : ∀ x : Fin (n + 1),
      x ∈ (liftTermSet I).1.map σ.toEmbedding ↔ σ.symm x ∈ (liftTermSet I).1 := fun x ↦ by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, hy, heq⟩ ↦ by simpa [← heq] using hy,
      fun h ↦ ⟨σ.symm x, h, σ.apply_symm_apply x⟩⟩
  split_ifs with hlast
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem] at hlast ⊢
    tauto
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem] at hlast ⊢
    tauto

private lemma extSymTermSetFun_comp {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 1))) (I : TermSet n) :
    extSymTermSetFun (σ * τ) I = extSymTermSetFun σ (extSymTermSetFun τ I) := by
  apply Subtype.ext
  ext i
  rw [mem_extSymTermSetFun_iff, mem_extSymTermSetFun_iff]
  have hlift : ∀ (J : TermSet n) (x : Fin (n + 1)),
      x ∈ (liftTermSet J).1 ↔ ∃ j : Fin n, j ∈ J.1 ∧ j.castSucc = x := fun J x ↦ by
    simp [liftTermSet_val, Finset.mem_map]
  have hmem_τ : ∀ x : Fin (n + 1),
      x ∈ (liftTermSet (extSymTermSetFun τ I)).1 ↔
        ((τ.symm (Fin.last n) ∈ (liftTermSet I).1) ≠ (τ.symm x ∈ (liftTermSet I).1)) := by
    intro x
    by_cases hx : x = Fin.last n
    · subst hx
      simp only [hlift, ne_eq, not_true_eq_false, iff_false, not_exists, not_and]
      intro j _ heq
      exact Fin.castSucc_ne_last j heq
    · have hlt : x.1 < n := by
        have := x.2
        have : x.1 ≠ n := fun h' ↦ hx (Fin.ext h')
        omega
      let j : Fin n := ⟨x.1, hlt⟩
      have hj : j.castSucc = x := Fin.ext rfl
      rw [← hj]
      constructor
      · intro hmem
        rcases (hlift _ _).mp hmem with ⟨k, hk, heq⟩
        have hkj : k = j := Fin.castSucc_injective n heq
        subst hkj
        exact (mem_extSymTermSetFun_iff τ I j).mp hk
      · intro h
        exact (hlift _ _).mpr ⟨j, (mem_extSymTermSetFun_iff τ I j).mpr h, rfl⟩
  rw [hmem_τ (σ.symm (Fin.last n)), hmem_τ (σ.symm i.castSucc)]
  simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  change (τ.symm (σ.symm (Fin.last n)) ∈ (liftTermSet I).1) ≠
      (τ.symm (σ.symm i.castSucc) ∈ (liftTermSet I).1) ↔ _
  tauto

private lemma extSymTermSetFun_one {n : ℕ} (I : TermSet n) : extSymTermSetFun 1 I = I := by
  apply Subtype.ext
  ext i
  rw [mem_extSymTermSetFun_iff]
  change (Fin.last n ∈ (liftTermSet I).1) ≠ (i.castSucc ∈ (liftTermSet I).1) ↔ i ∈ I.1
  have hlast : Fin.last n ∉ (liftTermSet I).1 := by
    simp only [liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro j _ heq; exact Fin.castSucc_ne_last j heq
  have hi : i.castSucc ∈ (liftTermSet I).1 ↔ i ∈ I.1 := by
    simp [liftTermSet_val, Finset.mem_map]
  tauto

/-- Equivalence of `TermSet n` induced by a permutation $\sigma \in Sym_{n+1}$ of the extended
terminals $[n; N]$. -/
def extSymTermSet {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : TermSet n ≃ TermSet n where
  toFun := extSymTermSetFun σ
  invFun := extSymTermSetFun σ⁻¹
  left_inv I := by rw [← extSymTermSetFun_comp, inv_mul_cancel, extSymTermSetFun_one]
  right_inv I := by rw [← extSymTermSetFun_comp, mul_inv_cancel, extSymTermSetFun_one]

/-- Membership characterization of `extSymTermSet`. -/
theorem mem_extSymTermSet_iff {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (I : TermSet n)
    (i : Fin n) :
    i ∈ (extSymTermSet σ I).1 ↔
      ((σ.symm (Fin.last n) ∈ (liftTermSet I).1) ≠ (σ.symm i.castSucc ∈ (liftTermSet I).1)) :=
  mem_extSymTermSetFun_iff σ I i

/-- Composition rule for `extSymTermSet`. -/
theorem extSymTermSet_mul {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 1))) (I : TermSet n) :
    extSymTermSet (σ * τ) I = extSymTermSet σ (extSymTermSet τ I) :=
  extSymTermSetFun_comp σ τ I

/-- Identity permutation acts trivially on `TermSet n`. -/
@[simp] theorem extSymTermSet_one {n : ℕ} (I : TermSet n) :
    extSymTermSet (1 : Equiv.Perm (Fin (n + 1))) I = I :=
  extSymTermSetFun_one I

/-- Linear equivalence on `SVec n` induced by $\sigma \in Sym_{n+1}$:
$(\sigma \cdot S)_I = S_{\sigma^{-1} \cdot I}$. -/
def extSymAction {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : SVec n ≃ₗ[ℝ] SVec n where
  toFun S I := S (extSymTermSet σ⁻¹ I)
  invFun S I := S (extSymTermSet σ I)
  left_inv S := by ext I; simp [← extSymTermSet_mul]
  right_inv S := by ext I; simp [← extSymTermSet_mul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation formula for `extSymAction`. -/
@[simp] theorem extSymAction_apply {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (S : SVec n)
    (I : TermSet n) : extSymAction σ S I = S (extSymTermSet σ⁻¹ I) := by rfl

/-- Group-action law for `extSymAction`. -/
theorem extSymAction_mul {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 1))) (S : SVec n) :
    extSymAction (σ * τ) S = extSymAction σ (extSymAction τ S) := by
  ext I
  simp [extSymAction_apply, mul_inv_rev, extSymTermSet_mul]

/-- The dual pairing is invariant under simultaneous $Sym_{n+1}$ action. -/
theorem dotDual_extSymAction {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (q S : SVec n) :
    dotDual (extSymAction σ q) (extSymAction σ S) = dotDual q S := by
  simp only [dotDual_apply, extSymAction_apply]
  exact Fintype.sum_equiv (extSymTermSet σ⁻¹) _ _ fun _ ↦ rfl

/-- Adjointness of `extSymAction`: $\langle \sigma \cdot q, S \rangle =
\langle q, \sigma^{-1} \cdot S \rangle$. -/
theorem dotDual_extSymAction_left {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (q S : SVec n) :
    dotDual (extSymAction σ q) S = dotDual q (extSymAction σ⁻¹ S) := by
  have h := dotDual_extSymAction σ q (extSymAction σ⁻¹ S)
  rw [← extSymAction_mul, mul_inv_cancel] at h
  have h1 : extSymAction (1 : Equiv.Perm (Fin (n + 1))) S = S := by ext I; simp
  rwa [h1] at h

private def graphPermFun {n N : ℕ} (h : n < N) (σ : Equiv.Perm (Fin (n + 1))) (v : Fin N) :
    Fin N :=
  if hv : v.1 < n then extTermVert h (σ ⟨v.1, by omega⟩)
  else if v.1 = N - 1 then extTermVert h (σ (Fin.last n))
  else v

private lemma graphPermFun_extTermVert {n N : ℕ} (h : n < N) (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) : graphPermFun h σ (extTermVert h i) = extTermVert h (σ i) := by
  unfold graphPermFun
  by_cases hi : i.1 < n
  · let k : Fin n := ⟨i.1, hi⟩
    have hk : i = k.castSucc := Fin.ext rfl
    rw [hk, extTermVert_castSucc]
    simp only [termVert_val, k.2, ↓reduceDIte]
    rfl
  · have hil : i = Fin.last n := Fin.ext (by simp; omega)
    subst hil
    simp only [extTermVert_last, sinkVert_val]
    have hlt : ¬ (N - 1 < n) := by omega
    simp [hlt]

private lemma graphPermFun_comp {n N : ℕ} (h : n < N) (σ τ : Equiv.Perm (Fin (n + 1)))
    (v : Fin N) : graphPermFun h (σ * τ) v = graphPermFun h σ (graphPermFun h τ v) := by
  by_cases hv1 : v.1 < n
  · let k : Fin n := ⟨v.1, hv1⟩
    have hv : v = extTermVert h k.castSucc := by
      rw [extTermVert_castSucc]
      exact Fin.ext (by simp [k])
    rw [hv, graphPermFun_extTermVert, graphPermFun_extTermVert, graphPermFun_extTermVert]
    rfl
  · by_cases hv2 : v.1 = N - 1
    · have hv : v = extTermVert h (Fin.last n) := by
        rw [extTermVert_last]
        exact Fin.ext (by simp [hv2])
      rw [hv, graphPermFun_extTermVert, graphPermFun_extTermVert, graphPermFun_extTermVert]
      rfl
    · simp [graphPermFun, hv1, hv2]

private lemma graphPermFun_one {n N : ℕ} (h : n < N) (v : Fin N) :
    graphPermFun h 1 v = v := by
  unfold graphPermFun
  split_ifs with hv1 hv2
  · let k : Fin n := ⟨v.1, hv1⟩
    change extTermVert h k.castSucc = v
    rw [extTermVert_castSucc]
    exact Fin.ext (by simp [k])
  · change extTermVert h (Fin.last n) = v
    rw [extTermVert_last]
    exact Fin.ext (by simp [hv2])
  · rfl

private def graphPerm {n N : ℕ} (h : n < N) (σ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin N) where
  toFun := graphPermFun h σ
  invFun := graphPermFun h σ⁻¹
  left_inv v := by rw [← graphPermFun_comp, inv_mul_cancel, graphPermFun_one]
  right_inv v := by rw [← graphPermFun_comp, mul_inv_cancel, graphPermFun_one]

/-- Extended terminal symmetry $Sym_{n+1}$ preserves realizability in $K_N$. -/
theorem extSymAction_isRealizableIn {n N : ℕ} (h : n < N) (σ : Equiv.Perm (Fin (n + 1)))
    {S : SVec n} (hS : IsRealizableIn h S) : IsRealizableIn h (extSymAction σ S) := by
  obtain ⟨w, hwp⟩ := (isRealizableIn_iff h S).mp hS
  obtain ⟨hw, rfl⟩ := (isValidPair_iff h S w).mp hwp
  rw [isRealizableIn_iff]
  let g := graphPerm h σ
  refine ⟨contractWeight g w, (isValidPair_iff _ _ _).mpr ⟨contractWeight_nonneg g hw, ?_⟩⟩
  ext I
  simp only [extSymAction_apply, sVecOfWeight_apply]
  let J := extSymTermSet σ⁻¹ I
  have hmemJ : ∀ i : Fin n, i ∈ J.1 ↔
      ((σ (Fin.last n) ∈ (liftTermSet I).1) ≠ (σ i.castSucc ∈ (liftTermSet I).1)) := by
    intro i
    have hinv : σ⁻¹.symm = σ := Equiv.symm_symm σ
    simpa [J, extSymTermSet, hinv] using mem_extSymTermSetFun_iff σ⁻¹ I i
  have hcut_equiv : ∀ W : Finset (Fin N), IsCutFor h I W →
      let W' : Finset (Fin N) := Finset.univ.filter fun v ↦ g v ∈ W
      (IsCutFor h J W' ∨ IsCutFor h J W'ᶜ) ∧
        cutWeight (contractWeight g w) W = cutWeight w W' := by
    intro W hW
    refine ⟨?_, cutWeight_contractWeight g w W⟩
    have hsink_iff : sinkVert (by omega) ∈ (Finset.univ.filter fun v ↦ g v ∈ W) ↔
        σ (Fin.last n) ∈ (liftTermSet I).1 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hgs : g (sinkVert (by omega)) = extTermVert h (σ (Fin.last n)) := by
        simpa [g, graphPerm, extTermVert_last] using graphPermFun_extTermVert h σ (Fin.last n)
      rw [hgs]
      by_cases hlt : (σ (Fin.last n)).1 < n
      · let k : Fin n := ⟨(σ (Fin.last n)).1, hlt⟩
        have hkeq : σ (Fin.last n) = k.castSucc := Fin.ext rfl
        rw [hkeq, extTermVert_castSucc, hW.2 k]
        simp [liftTermSet_val, Finset.mem_map]
      · have hlast : σ (Fin.last n) = Fin.last n := Fin.ext (by simp; omega)
        rw [hlast, extTermVert_last]
        have hnl : Fin.last n ∉ (liftTermSet I).1 := by
          simp only [liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro j _ heq; exact Fin.castSucc_ne_last j heq
        exact iff_of_false hW.1 hnl
    have hterm_iff : ∀ i : Fin n,
        termVert h i ∈ (Finset.univ.filter fun v ↦ g v ∈ W) ↔
          σ i.castSucc ∈ (liftTermSet I).1 := by
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hgt : g (termVert h i) = extTermVert h (σ i.castSucc) := by
        simpa [g, graphPerm, extTermVert_castSucc] using graphPermFun_extTermVert h σ i.castSucc
      rw [hgt]
      by_cases hlt : (σ i.castSucc).1 < n
      · let k : Fin n := ⟨(σ i.castSucc).1, hlt⟩
        have hkeq : σ i.castSucc = k.castSucc := Fin.ext rfl
        rw [hkeq, extTermVert_castSucc, hW.2 k]
        simp [liftTermSet_val, Finset.mem_map]
      · have hlast : σ i.castSucc = Fin.last n := Fin.ext (by simp; omega)
        rw [hlast, extTermVert_last]
        have hnl : Fin.last n ∉ (liftTermSet I).1 := by
          simp only [liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro j _ heq; exact Fin.castSucc_ne_last j heq
        exact iff_of_false hW.1 hnl
    by_cases hs : σ (Fin.last n) ∈ (liftTermSet I).1
    · right
      refine ⟨by rw [Finset.mem_compl, not_not]; exact hsink_iff.mpr hs, fun i ↦ ?_⟩
      rw [Finset.mem_compl, hterm_iff i, hmemJ i]
      by_cases hp : σ i.castSucc ∈ (liftTermSet I).1
      · simp only [hs, hp, ne_eq, not_true_eq_false]
      · simp only [hs, hp, ne_eq, not_false_eq_true, eq_iff_iff, true_iff]
    · left
      refine ⟨fun h0 ↦ hs (hsink_iff.mp h0), fun i ↦ ?_⟩
      rw [hterm_iff i, hmemJ i]
      by_cases hp : σ i.castSucc ∈ (liftTermSet I).1
      · simp only [hs, hp, ne_eq, eq_iff_iff, false_iff, not_true_eq_false, not_false_eq_true]
      · simp only [hs, hp, ne_eq, not_true_eq_false]
  apply le_antisymm
  · rw [le_minCutWeight_iff]
    intro W hW
    obtain ⟨hcases, hcw⟩ := hcut_equiv W hW
    rw [hcw]
    rcases hcases with h1 | h2
    · exact minCutWeight_le h w h1
    · rw [← cutWeight_compl w]; exact minCutWeight_le h w h2
  · obtain ⟨W₀, hW₀, hWeq⟩ := exists_cut_eq_minCutWeight h w J
    let Wraw : Finset (Fin N) := W₀.image g
    let W : Finset (Fin N) := if sinkVert (by omega) ∈ Wraw then Wrawᶜ else Wraw
    have hpull_raw : (Finset.univ.filter fun v : Fin N ↦ g v ∈ Wraw) = W₀ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Wraw, Finset.mem_image]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ g.injective heq ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
    have hWcw : cutWeight (contractWeight g w) W = cutWeight w W₀ := by
      simp only [W]
      split_ifs
      · rw [cutWeight_compl, cutWeight_contractWeight g w Wraw, hpull_raw]
      · rw [cutWeight_contractWeight g w Wraw, hpull_raw]
    have hW : IsCutFor h I W := by
      refine ⟨?_, fun i ↦ ?_⟩
      · simp only [W]; split_ifs with hs <;> simp [hs]
      · have hraw_mem : ∀ x : Fin (n + 1), extTermVert h x ∈ Wraw ↔
            extTermVert h (σ⁻¹ x) ∈ W₀ := by
          intro x
          simp only [Wraw, Finset.mem_image]
          have hgx : g (extTermVert h (σ⁻¹ x)) = extTermVert h x := by
            have := graphPermFun_extTermVert h σ (σ⁻¹ x)
            simpa [g, graphPerm] using this
          exact ⟨fun ⟨u, hu, heq⟩ ↦ (g.injective (heq.trans hgx.symm)) ▸ hu,
            fun h0 ↦ ⟨_, h0, hgx⟩⟩
        have hW₀_ext : ∀ y : Fin (n + 1), extTermVert h y ∈ W₀ ↔ y ∈ (liftTermSet J).1 := by
          intro y
          by_cases hy : y.1 < n
          · let k : Fin n := ⟨y.1, hy⟩
            have hkeq : y = k.castSucc := Fin.ext rfl
            rw [hkeq, extTermVert_castSucc, hW₀.2 k]
            simp [liftTermSet_val, Finset.mem_map]
          · have hyl : y = Fin.last n := Fin.ext (by simp; omega)
            rw [hyl, extTermVert_last]
            have hnl : Fin.last n ∉ (liftTermSet J).1 := by
              simp only [liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply, not_exists,
                not_and]
              intro j _ heq; exact Fin.castSucc_ne_last j heq
            exact iff_of_false hW₀.1 hnl
        have hraw_sink : sinkVert (by omega) ∈ Wraw ↔
            σ⁻¹ (Fin.last n) ∈ (liftTermSet J).1 := by
          rw [← extTermVert_last h, hraw_mem, hW₀_ext]
        have hraw_term : termVert h i ∈ Wraw ↔
            σ⁻¹ i.castSucc ∈ (liftTermSet J).1 := by
          rw [← extTermVert_castSucc h i, hraw_mem, hW₀_ext]
        have hI_eq : I = extSymTermSet σ J := by
          simp [J, ← extSymTermSet_mul]
        have hmemI := mem_extSymTermSetFun_iff σ J i
        have hI_iff : i ∈ I.1 ↔
            ((σ⁻¹ (Fin.last n) ∈ (liftTermSet J).1) ≠ (σ⁻¹ i.castSucc ∈ (liftTermSet J).1)) := by
          conv_lhs => rw [hI_eq]
          exact hmemI
        rw [hI_iff]
        simp only [W]
        by_cases hs : sinkVert (by omega) ∈ Wraw
        · simp only [hs, ↓reduceIte, Finset.mem_compl, hraw_term]
          have hs' := hraw_sink.mp hs
          by_cases hp : σ⁻¹ i.castSucc ∈ (liftTermSet J).1
          · simp only [hs', hp, ne_eq, not_true_eq_false]
          · simp only [hs', hp, ne_eq, not_false_eq_true, eq_iff_iff, true_iff]
        · simp only [hs, ↓reduceIte, hraw_term]
          have hs' : σ⁻¹ (Fin.last n) ∉ (liftTermSet J).1 := fun h1 ↦ hs (hraw_sink.mpr h1)
          by_cases hp : σ⁻¹ i.castSucc ∈ (liftTermSet J).1
          · simp only [hs', hp, ne_eq, eq_iff_iff, false_iff, not_true_eq_false, not_false_eq_true]
          · simp only [hs', hp, ne_eq, not_true_eq_false]
    calc minCutWeight h (contractWeight g w) I
        ≤ cutWeight (contractWeight g w) W := minCutWeight_le h _ hW
      _ = cutWeight w W₀ := hWcw
      _ = minCutWeight h w J := hWeq

/-- Extended terminal symmetry $Sym_{n+1}$ preserves membership in $H_n$. -/
theorem extSymAction_mem_hecCone {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) {S : SVec n} :
    extSymAction σ S ∈ hecCone n ↔ S ∈ hecCone n := by
  constructor
  · intro hS
    rw [mem_hecCone_iff] at hS ⊢
    rcases hS with ⟨N, h, hR⟩
    have hR' := extSymAction_isRealizableIn h σ⁻¹ hR
    rw [← extSymAction_mul, inv_mul_cancel] at hR'
    have h1 : extSymAction (1 : Equiv.Perm (Fin (n + 1))) S = S := by ext I; simp
    rw [h1] at hR'
    exact ⟨N, h, hR'⟩
  · intro hS
    rw [mem_hecCone_iff] at hS ⊢
    rcases hS with ⟨N, h, hR⟩
    exact ⟨N, h, extSymAction_isRealizableIn h σ hR⟩

/-- Extended terminal symmetry $Sym_{n+1}$ preserves membership in $H_{N, n}$. -/
theorem extSymAction_mem_hecBoundCone {n N : ℕ} (h : n < N) (σ : Equiv.Perm (Fin (n + 1)))
    {S : SVec n} : extSymAction σ S ∈ hecBoundCone h ↔ S ∈ hecBoundCone h := by
  have hle : ∀ τ : Equiv.Perm (Fin (n + 1)),
      (hecBoundCone h).map (extSymAction τ).toLinearMap ≤ hecBoundCone h := by
    intro τ
    rw [hecBoundCone_def]
    refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
    intro T hT
    exact PointedCone.subset_hull (extSymAction_isRealizableIn h τ hT)
  constructor
  · intro hS
    have h1 := hle σ⁻¹ (Submodule.mem_map_of_mem hS)
    change extSymAction σ⁻¹ (extSymAction σ S) ∈ hecBoundCone h at h1
    rw [← extSymAction_mul, inv_mul_cancel] at h1
    have h2 : extSymAction (1 : Equiv.Perm (Fin (n + 1))) S = S := by ext I; simp
    rwa [h2] at h1
  · intro hS
    exact hle σ (Submodule.mem_map_of_mem hS)

end Papers.arxiv_2102_07535
