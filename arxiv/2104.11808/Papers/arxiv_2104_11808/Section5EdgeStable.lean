module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Libor Barto, Zarathustra Brady, Andrei
   Bulatov, Marcin Kozik, Dmitriy Zhuk, "Unifying the Three Algebraic Approaches to the CSP via
   Minimal Taylor Algebras", arXiv:2104.11808, https://arxiv.org/abs/2104.11808, DOI:
   https://doi.org/10.46298/theoretics.24.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11808.Defs
import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.Section4Edges
import Papers.arxiv_2104_11808.Section5General
import Papers.arxiv_2104_11808.Section5MajClone
import Papers.arxiv_2104_11808.Section5EdgeQuotients
import Papers.arxiv_2104_11808.Section5Edges
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Absorption Implies Edge Stability and `s`-Closed Characterization (Lemma C.10, Proposition C.12)

This module proves:
- `eq_univ_of_absorbsAny_affineMalcev`: no affine Mal'cev algebra has a proper nonempty absorbing
  subset;
- `lem_absorption_implies_stable` (Lemma C.10): absorbing sets are stable under semilattice and
  abelian edges, and 2-absorbing sets are stable under all edges;
- `prop_s_closed_bin` (Proposition C.12): characterization of 2-absorbing `s`-closed subsets via
  proper 2-absorbing subuniverses of 2-generated subalgebras and directed `s`-walks.
-/

namespace Papers.arxiv_2104_11808

universe u v

public section

/-! ### Helper: No Proper Nonempty Absorbing Subset in an Affine Mal'cev Algebra -/

/-- No affine Mal'cev algebra has a proper nonempty absorbing subset. -/
theorem eq_univ_of_absorbsAny_affineMalcev {σ : AlgSignature.{u}} {Q : Type v}
    {𝒬 : FinAlg σ Q} (grp : AddCommGroup Q)
    (hclone : 𝒬.clone =
      (FinAlg.ofOp (n := 3) (by decide) (fun x : Fin 3 → Q => x 0 - x 1 + x 2)).clone)
    {D : Set Q} (hDne : D.Nonempty) (hDabs : 𝒬.AbsorbsAny D) : D = Set.univ := by
  let _ : AddCommGroup Q := grp
  let ℳ := FinAlg.ofOp (n := 3) (by decide) (fun x : Fin 3 → Q => x 0 - x 1 + x 2)
  obtain ⟨hDsub, n, f, hf_clo, hf_abs⟩ := hDabs
  have hfM : ℳ.TermOp n f := by rw [← FinAlg.mem_clone_iff, ← hclone]; exact hf_clo
  -- Every `k`-ary term of `ℳ` is an integer affine combination `∑ c_i • x_i` with `∑ c_i = 1`!
  have haff_form : ∀ {k} {g : (Fin k → Q) → Q}, ℳ.TermOp k g →
      ∃ c : Fin k → ℤ, (∑ i, c i) = 1 ∧ ∀ x : Fin k → Q, g x = ∑ i, c i • x i := by
    intro k g hg
    induction hg with
    | proj i =>
      classical
      refine ⟨fun j => if j = i then 1 else 0, by simp, fun x => by simp⟩
    | @comp s _ _ gs _ ih =>
      cases s
      choose cs hcs hgeq using ih
      let i0 : Fin ((AlgSignature.single 3 (by decide)).arity PUnit.unit) := ⟨0, by decide⟩
      let i1 : Fin ((AlgSignature.single 3 (by decide)).arity PUnit.unit) := ⟨1, by decide⟩
      let i2 : Fin ((AlgSignature.single 3 (by decide)).arity PUnit.unit) := ⟨2, by decide⟩
      refine ⟨fun j => cs i0 j - cs i1 j + cs i2 j, ?_, fun x => ?_⟩
      · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hcs i0, hcs i1, hcs i2]; omega
      · change gs i0 x - gs i1 x + gs i2 x = _
        rw [hgeq i0 x, hgeq i1 x, hgeq i2 x, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [add_zsmul, sub_zsmul]; abel
  obtain ⟨c, hcsum, hfeq⟩ := haff_form hfM
  obtain ⟨d₀, hd₀⟩ := hDne
  -- `D` is closed under `x - y + z`, so `{x - d₀ | x ∈ D}` is closed under addition!
  have hmal_in : (fun x : Fin 3 → Q => x 0 - x 1 + x 2) ∈ 𝒬.clone.ops 3 := by
    rw [hclone]; exact ℳ.interp_mem_clone PUnit.unit
  have hD_mal : ∀ x y z : Q, x ∈ D → y ∈ D → z ∈ D → x - y + z ∈ D := fun x y z hx hy hz =>
    hDsub.termOp (FinAlg.mem_clone_iff.mp hmal_in) (x := ![x, y, z])
      (fun i => by fin_cases i; exacts [hx, hy, hz])
  have hD_sum : ∀ (s : Finset (Fin n)) (v : Fin n → Q), (∀ i ∈ s, d₀ + v i ∈ D) →
      d₀ + ∑ i ∈ s, v i ∈ D := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; simpa using hd₀
    | insert k s hk ih =>
      intro v hv
      rw [Finset.sum_insert hk]
      have h1 : d₀ + v k ∈ D := hv k (Finset.mem_insert_self k s)
      have h2 : d₀ + ∑ i ∈ s, v i ∈ D := ih v (fun i hi => hv i (Finset.mem_insert_of_mem hi))
      have heq : (d₀ + v k) - d₀ + (d₀ + ∑ i ∈ s, v i) = d₀ + (v k + ∑ i ∈ s, v i) := by abel
      rw [← heq]
      exact hD_mal _ _ _ h1 hd₀ h2
  have hsz : ∀ (s : Finset (Fin n)) (a : Q), (∑ j ∈ s, c j • a) = (∑ j ∈ s, c j) • a := by
    classical
    intro s a
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih => simp [Finset.sum_insert hk, add_zsmul, ih]
  ext y; simp only [Set.mem_univ, iff_true]
  have hterm : ∀ i : Fin n, d₀ + c i • (y - d₀) ∈ D := by
    intro i
    let u : Fin n → Q := Function.update (fun _ => d₀) i y
    have hfu : f u ∈ D := hf_abs u fun j₁ j₂ hne => by
      by_cases h1 : j₁ = i
      · subst h1; exact Or.inr (by simp [u, Function.update_of_ne hne.symm, hd₀])
      · exact Or.inl (by simp [u, Function.update_of_ne h1, hd₀])
    have hval : f u = d₀ + c i • (y - d₀) := by
      rw [hfeq u]
      have hsub : (∑ j : Fin n, c j • (u j - d₀)) = c i • (y - d₀) := by
        rw [Finset.sum_eq_single i]
        · simp [u]
        · intro j _ hji; simp [u, Function.update_of_ne hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have h1 : (∑ j : Fin n, c j • u j) - d₀ = ∑ j : Fin n, c j • (u j - d₀) := by
        simp_rw [zsmul_sub, Finset.sum_sub_distrib]
        rw [hsz Finset.univ d₀, hcsum, one_zsmul]
      rw [hsub] at h1
      calc (∑ j : Fin n, c j • u j) = d₀ + ((∑ j : Fin n, c j • u j) - d₀) := by abel
        _ = d₀ + c i • (y - d₀) := by rw [h1]
    rwa [hval] at hfu
  have hall := hD_sum Finset.univ (fun i => c i • (y - d₀)) (fun i _ => hterm i)
  have hsum_eq : d₀ + ∑ i : Fin n, c i • (y - d₀) = y := by
    rw [hsz Finset.univ (y - d₀), hcsum, one_zsmul]; abel
  rwa [hsum_eq] at hall

/-! ### Lemma C.10 (`lem:absorption_implies_stable`) -/

/-- Lemma C.10 (`lem:absorption_implies_stable`): in a finite idempotent minimal Taylor algebra `𝒜`,
every absorbing set is stable under all semilattice and abelian edges, and every 2-absorbing set is
stable under all edges. -/
theorem lem_absorption_implies_stable {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor)
    {B : Set A} :
    (𝒜.IsAbsorbingSetAny B → 𝒜.IsStableUnderSemilatticeAndAbelianEdges B) ∧
    (𝒜.Absorbs 2 B → 𝒜.IsStableUnderAllEdges B) := by
  -- Helper: pushing an absorbing set `B ◁_k 𝒜` to `(B ∩ E)/θ ◁_k ℰ/θ`.
  have hpush : ∀ {b a : A} (θ : (𝒜.sgPairAlg b a).Congruence) {k : ℕ}
      (hBsub : 𝒜.IsSubuniverse B) (hBabs : 𝒜.IsAbsorbingSet k B),
      ((𝒜.sgPairAlg b a).quotient θ).Absorbs k
        {q | ∃ x : 𝒜.sgPair b a, x.1 ∈ B ∧ Quotient.mk θ.toSetoid x = q} := by
    intro b a θ k hBsub ⟨f, hf_clo, hf_abs⟩
    let ℰ := 𝒜.sgPairAlg b a
    let 𝒬 := ℰ.quotient θ
    let D : Set (Quotient θ.toSetoid) :=
      {q | ∃ x : 𝒜.sgPair b a, x.1 ∈ B ∧ Quotient.mk θ.toSetoid x = q}
    have hDsub : 𝒬.IsSubuniverse D := fun s qs hqs => by
      choose xs hxsB hxsQ using hqs
      refine ⟨ℰ.interp s xs, hBsub s (fun i => (xs i).1) hxsB, ?_⟩
      have hq : qs = fun i => Quotient.mk θ.toSetoid (xs i) := funext fun i => (hxsQ i).symm
      rw [hq, FinAlg.quotient_interp_mk]
    obtain ⟨fE, hfE_term, hfE_eq⟩ :=
      termOp_restrict_spec (𝒜.sg_isSubuniverse {b, a}) (FinAlg.mem_clone_iff.mp hf_clo)
    obtain ⟨fQ, hfQ_term, hfQ_eq⟩ := (ℰ.quotientHom θ).map_termOp hfE_term
    have hfQ_mk : ∀ u : Fin k → 𝒜.sgPair b a,
        Quotient.mk θ.toSetoid (fE u) = fQ (fun i => Quotient.mk θ.toSetoid (u i)) := hfQ_eq
    refine ⟨hDsub, fQ, FinAlg.mem_clone_iff.mpr hfQ_term, fun qs hqs => ?_⟩
    classical
    have hpick : ∀ i : Fin k, ∃ x : 𝒜.sgPair b a,
        Quotient.mk θ.toSetoid x = qs i ∧ (qs i ∈ D → x.1 ∈ B) := by
      intro i
      by_cases hi : qs i ∈ D
      · obtain ⟨x, hxB, hxQ⟩ := hi; exact ⟨x, hxQ, fun _ => hxB⟩
      · obtain ⟨x, hxQ⟩ := Quotient.exists_rep (qs i); exact ⟨x, hxQ, fun h => (hi h).elim⟩
    choose xs hxsQ hxsB using hpick
    refine ⟨fE xs, ?_, ?_⟩
    · rw [show (fE xs).1 = f (fun i => (xs i).1) from hfE_eq xs]
      exact hf_abs (fun i => (xs i).1) fun i j hne => (hqs i j hne).imp (hxsB i) (hxsB j)
    · rw [hfQ_mk xs]; congr 1; funext i; exact hxsQ i
  have hsem_or_ab : 𝒜.IsAbsorbingSetAny B → 𝒜.IsStableUnderSemilatticeAndAbelianEdges B := by
    intro habs b a θ hθ ⟨x₀, hx₀rel, hx₀B⟩ y
    have hBsub : 𝒜.IsSubuniverse B := thm_AbsIsSubuniv hid hMT habs
    obtain ⟨k, hBk⟩ := habs
    have hDabs := hpush θ hBsub hBk
    let ℰ := 𝒜.sgPairAlg b a
    let 𝒬 := ℰ.quotient θ
    let D : Set (Quotient θ.toSetoid) :=
      {q | ∃ x : 𝒜.sgPair b a, x.1 ∈ B ∧ Quotient.mk θ.toSetoid x = q}
    have hbD : 𝒜.sgPairLeft b a θ ∈ D := ⟨x₀, hx₀B, Quotient.sound (θ.iseqv.symm hx₀rel)⟩
    have hDuniv : D = Set.univ := by
      rcases hθ with hsem | hab
      · obtain ⟨⟨e, heb, hea, hec⟩, _, _⟩ := thm_minimaledgesquotients_semilattice hid hMT hsem
        obtain ⟨_, fQ, hfQ_clo, hfQ_abs⟩ := hDabs
        let gB : (Fin k → Bool) → Bool := fun v => e (fQ (fun i => e.symm (v i)))
        have hgB_in : gB ∈ orClone.ops k := by
          rw [← hec]
          change (fun q => e.symm (gB (fun i => e (q i)))) ∈ 𝒬.clone.ops k
          convert hfQ_clo using 1; funext q; simp [gB]
        obtain ⟨S, ⟨i₀, hi₀⟩, hS⟩ := orClone_true_absorbs hgB_in
        have haD : 𝒜.sgPairRight b a θ ∈ D := by
          let u : Fin k → Quotient θ.toSetoid :=
            Function.update (fun _ => 𝒜.sgPairLeft b a θ) i₀ (𝒜.sgPairRight b a θ)
          have hfu : fQ u ∈ D := hfQ_abs u fun i j hne => by
            by_cases h1 : i = i₀
            · subst h1
              refine Or.inr ?_
              rw [show u j = 𝒜.sgPairLeft b a θ by simp [u, Function.update_of_ne hne.symm]]
              exact hbD
            · refine Or.inl ?_
              rw [show u i = 𝒜.sgPairLeft b a θ by simp [u, Function.update_of_ne h1]]
              exact hbD
          have hfeq : fQ u = 𝒜.sgPairRight b a θ := by
            apply e.injective
            rw [hea]
            have h1 : e (fQ u) = gB (fun i => e (u i)) := by
              dsimp only [gB]; congr 1; congr 1; funext i; exact (e.symm_apply_apply _).symm
            rw [h1, hS]
            exact ⟨i₀, hi₀, by simp [u, hea]⟩
          rwa [hfeq] at hfu
        ext q; simp only [Set.mem_univ, iff_true]
        cases hq : e q
        · have : q = 𝒜.sgPairLeft b a θ := e.injective (hq.trans heb.symm)
          rwa [this]
        · have : q = 𝒜.sgPairRight b a θ := e.injective (hq.trans hea.symm)
          rwa [this]
      · obtain ⟨grp, h𝒬eq, _, _, _, _⟩ := thm_minimaledgesquotients_abelian hid hMT hab
        exact eq_univ_of_absorbsAny_affineMalcev grp h𝒬eq ⟨_, hbD⟩ ⟨hDabs.1, k, hDabs.2⟩
    obtain ⟨z, hzB, hzQ⟩ := hDuniv ▸ Set.mem_univ (Quotient.mk θ.toSetoid y)
    exact ⟨z, @Quotient.exact _ θ.toSetoid y z hzQ.symm, hzB⟩
  refine ⟨hsem_or_ab, fun hB2 b a θ hθ => ?_⟩
  rcases hθ with hsem | hmaj | hab
  · exact hsem_or_ab ⟨2, hB2.2⟩ b a θ (Or.inl hsem)
  · rintro ⟨x₀, hx₀rel, hx₀B⟩ y
    obtain ⟨⟨e, _, _, hec⟩, _, _⟩ := thm_minimaledgesquotients_majority hid hMT hmaj
    have hD2 := hpush θ hB2.1 hB2.2
    let ℰ := 𝒜.sgPairAlg b a
    let 𝒬 := ℰ.quotient θ
    let D : Set (Quotient θ.toSetoid) :=
      {q | ∃ x : 𝒜.sgPair b a, x.1 ∈ B ∧ Quotient.mk θ.toSetoid x = q}
    have hDne : D.Nonempty := ⟨𝒜.sgPairLeft b a θ, x₀, hx₀B, Quotient.sound (θ.iseqv.symm hx₀rel)⟩
    have hDuniv : D = Set.univ := by
      by_contra hprop
      let DB : Set Bool := {c | e.symm c ∈ D}
      have hDBnt : IsNontrivial DB := by
        refine ⟨⟨e hDne.some, by simpa [DB] using hDne.some_mem⟩, fun hall => hprop ?_⟩
        ext q; exact ⟨fun _ => trivial, fun _ => by
          have : e q ∈ DB := hall ▸ Set.mem_univ (e q)
          simpa [DB] using this⟩
      obtain ⟨hDsub, fQ, hfQ_clo, hfQ_abs⟩ := hD2
      let gB : (Fin 2 → Bool) → Bool := fun v => e (fQ (fun i => e.symm (v i)))
      have hgB_in : gB ∈ majClone.ops 2 := by
        rw [← hec]
        change (fun q => e.symm (gB (fun i => e (q i)))) ∈ 𝒬.clone.ops 2
        convert hfQ_clo using 1; funext q; simp [gB]
      have hDB2 : (FinAlg.ofOp (by decide : 0 < 3) FinAlg.majBoolOp).Absorbs 2 DB := by
        refine ⟨fun s v hv => ?_, gB, hgB_in, fun v hv => ?_⟩
        · cases s
          have hmajQ : (fun q => e.symm (FinAlg.majBoolOp (fun i => e (q i)))) ∈ 𝒬.clone.ops 3 := by
            change FinAlg.majBoolOp ∈ (𝒬.clone.mapEquiv e).ops 3
            rw [hec]
            exact (FinAlg.ofOp (by decide : 0 < 3) FinAlg.majBoolOp).interp_mem_clone PUnit.unit
          have hm := hDsub.termOp (FinAlg.mem_clone_iff.mp hmajQ) (x := fun i => e.symm (v i)) hv
          change e.symm (FinAlg.majBoolOp v) ∈ D
          convert hm using 1
          congr 1; congr 1; funext i; exact (e.apply_symm_apply (v i)).symm
        · change e.symm (e (fQ (fun i => e.symm (v i)))) ∈ D
          rw [e.symm_apply_apply]
          exact hfQ_abs (fun i => e.symm (v i)) hv
      exact no_nontrivial_absorbs2_of_clone_le_majClone (le_refl majClone) DB hDB2 hDBnt
    obtain ⟨z, hzB, hzQ⟩ := hDuniv ▸ Set.mem_univ (Quotient.mk θ.toSetoid y)
    exact ⟨z, @Quotient.exact _ θ.toSetoid y z hzQ.symm, hzB⟩
  · exact hsem_or_ab ⟨2, hB2.2⟩ b a θ (Or.inr hab)

/-! ### Helper: `s`-Edges in Subalgebras and Homomorphic Images -/

/-- In a minimal Taylor algebra, `(a, b)` is an `s`-edge iff `a ≠ b`, `{a, b}` is a subuniverse,
and there is `t ∈ Clo₂(𝒜)` with `t(a, b) = t(b, a) = b`. -/
theorem isSEdge_iff_thin {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor) (a b : A) :
    𝒜.IsSEdge a b ↔
      a ≠ b ∧ 𝒜.IsSubuniverse ({a, b} : Set A) ∧
      ∃ t : (Fin 2 → A) → A, t ∈ 𝒜.clone.ops 2 ∧ t ![a, b] = b ∧ t ![b, a] = b := by
  constructor
  · intro hs
    obtain ⟨hsub, hsg, hbot⟩ := prop_thin_semilattice hid hMT hs
    obtain ⟨θ, hθwit, _⟩ := hs
    have hθ : θ = FinAlg.Congruence.bot (𝒜.sgPairAlg a b) := hbot θ hθwit
    subst hθ
    obtain ⟨hprop, t, ht_clo, _, htab, htba, _⟩ := hθwit
    have hne : a ≠ b := fun he => by
      subst he
      apply hprop
      ext x y
      have hx : x.1 = a := by
        have hx' : x.1 ∈ ({a, a} : Set A) := hsg ▸ x.2
        rcases hx' with h | h <;> exact h
      have hy : y.1 = a := by
        have hy' : y.1 ∈ ({a, a} : Set A) := hsg ▸ y.2
        rcases hy' with h | h <;> exact h
      exact ⟨fun _ => trivial, fun _ => Subtype.ext (hx.trans hy.symm)⟩
    exact ⟨hne, hsub, t, ht_clo, congrArg Subtype.val htab, congrArg Subtype.val htba⟩
  · rintro ⟨hne, hsub, t, ht_clo, htab, htba⟩
    have hsg : 𝒜.sgPair a b = {a, b} :=
      Set.Subset.antisymm (𝒜.sg_min hsub (Set.Subset.refl _)) (𝒜.subset_sg _)
    have htaa : t ![a, a] = a :=
      (by congr 1; ext i; fin_cases i <;> rfl : t ![a, a] = t (fun _ => a)).trans
        ((FinAlg.mem_clone_iff.mp ht_clo).idempotent hid a)
    have htbb : t ![b, b] = b :=
      (by congr 1; ext i; fin_cases i <;> rfl : t ![b, b] = t (fun _ => b)).trans
        ((FinAlg.mem_clone_iff.mp ht_clo).idempotent hid b)
    have hbot_wit : 𝒜.IsSemilatticeEdgeWitness a b (FinAlg.Congruence.bot (𝒜.sgPairAlg a b)) :=
      isSemilatticeEdgeWitness_bot hne ht_clo htaa htab htba htbb
    have hbot_max : (FinAlg.Congruence.bot (𝒜.sgPairAlg a b)).IsMaximal :=
      (thm_minimaledgesquotients_semilattice hid hMT hbot_wit).2.1
    refine ⟨FinAlg.Congruence.bot (𝒜.sgPairAlg a b), hbot_wit, hbot_max, fun a' b' ha' hb' => ?_⟩
    have hae : a'.1 = a := (congrArg Subtype.val ha').symm
    have hbe : b'.1 = b := (congrArg Subtype.val hb').symm
    rw [hae, hbe]

/-- An `s`-edge in a subalgebra `𝒜|_S` is an `s`-edge in `𝒜`, and conversely any `s`-edge in `𝒜`
with both endpoints in `S` is an `s`-edge in `𝒜|_S`. -/
theorem isSEdge_restrict_iff {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor)
    {S : Set A} (hS : 𝒜.IsSubuniverse S) (a b : S) :
    (𝒜.restrict S hS).IsSEdge a b ↔ 𝒜.IsSEdge a.1 b.1 := by
  have hSid : (𝒜.restrict S hS).IsIdempotent := fun s x => Subtype.ext (hid s x.1)
  have hSMT : (𝒜.restrict S hS).IsMinimalTaylor := prop_MinimalVariety_restrict hid hMT hS
  rw [isSEdge_iff_thin hSid hSMT a b, isSEdge_iff_thin hid hMT a.1 b.1]
  constructor
  · rintro ⟨hne, hsub, tS, htS_clo, htab, htba⟩
    obtain ⟨t, ht_term, ht_eq⟩ := FinAlg.termOp_of_restrict hS (FinAlg.mem_clone_iff.mp htS_clo)
    refine ⟨fun he => hne (Subtype.ext he), ?_, t, FinAlg.mem_clone_iff.mpr ht_term, ?_, ?_⟩
    · intro sym x hx
      have hxS : ∀ i, x i ∈ S := fun i => by
        rcases hx i with h | h
        · rw [h]; exact a.2
        · rw [h]; exact b.2
      have hm := hsub sym (fun i => ⟨x i, hxS i⟩) fun i => by
        rcases hx i with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      rcases hm with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    · have h1 := ht_eq ![a, b]; rw [htab] at h1
      exact (by congr 1; funext i; fin_cases i <;> rfl :
        t ![a.1, b.1] = t fun i => (![a, b] i).1).trans h1.symm
    · have h1 := ht_eq ![b, a]; rw [htba] at h1
      exact (by congr 1; funext i; fin_cases i <;> rfl :
        t ![b.1, a.1] = t fun i => (![b, a] i).1).trans h1.symm
  · rintro ⟨hne, hsub, t, ht_clo, htab, htba⟩
    obtain ⟨tS, htS_term, htS_eq⟩ :=
      termOp_restrict_spec hS (FinAlg.mem_clone_iff.mp ht_clo)
    refine ⟨fun he => hne (congrArg Subtype.val he), ?_, tS, FinAlg.mem_clone_iff.mpr htS_term, ?_,
      ?_⟩
    · intro sym x hx
      have hm := hsub sym (fun i => (x i).1) fun i => by
        rcases hx i with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (congrArg Subtype.val h)
      rcases hm with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · apply Subtype.ext; rw [htS_eq]
      exact (by congr 1; funext i; fin_cases i <;> rfl :
        t (fun i => (![a, b] i).1) = t ![a.1, b.1]).trans htab
    · apply Subtype.ext; rw [htS_eq]
      exact (by congr 1; funext i; fin_cases i <;> rfl :
        t (fun i => (![b, a] i).1) = t ![b.1, a.1]).trans htba

/-- Every subset stable under all semilattice edges is `s`-closed. -/
theorem isSClosed_of_stable_semilattice {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor)
    {B : Set A} (hstab : ∀ b a θ, 𝒜.IsSemilatticeEdgeWitness b a θ →
      𝒜.IsStableUnderWitness B b a θ) :
    𝒜.IsSClosed B := by
  intro b hb a hs
  obtain ⟨_, hsg, hbot⟩ := prop_thin_semilattice hid hMT hs
  obtain ⟨θ, hθwit, _⟩ := hs
  have hθ : θ = FinAlg.Congruence.bot (𝒜.sgPairAlg b a) := hbot θ hθwit
  subst hθ
  have hst := hstab b a (FinAlg.Congruence.bot (𝒜.sgPairAlg b a)) hθwit
    ⟨⟨b, 𝒜.left_mem_sgPair b a⟩, rfl, hb⟩ ⟨a, 𝒜.right_mem_sgPair b a⟩
  obtain ⟨z, hzrel, hzB⟩ := hst
  have hza : z.1 = a := (congrArg Subtype.val hzrel).symm
  exact hza ▸ hzB

/-! ### Proposition C.12 (`prop:s-closed-bin`) -/

/-- Proposition C.12 (`prop:s-closed-bin`): for an `s`-closed subset `B` of a finite idempotent
minimal Taylor algebra `𝒜`, the following are equivalent:
(a) `B ◁_2 𝒜`;
(b) for all `a ∉ B` and `b ∈ B`, `Sg_𝒜(a, b)` has a nontrivial 2-absorbing subuniverse;
(c) for all `a : A` and `b ∈ B`, there is a directed `s`-walk inside `Sg_𝒜(a, b)` from `a` to some
    element of `B`. -/
theorem prop_s_closed_bin {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor)
    {B : Set A} (hBsc : 𝒜.IsSClosed B) :
    (𝒜.Absorbs 2 B ↔
      ∀ a ∉ B, ∀ b ∈ B,
        ∃ C : Set (𝒜.sgPair a b), IsNontrivial C ∧ (𝒜.sgPairAlg a b).Absorbs 2 C) ∧
    ((∀ a ∉ B, ∀ b ∈ B,
        ∃ C : Set (𝒜.sgPair a b), IsNontrivial C ∧ (𝒜.sgPairAlg a b).Absorbs 2 C) ↔
      ∀ a : A, ∀ b ∈ B, ∃ c ∈ B, ∃ hc : c ∈ 𝒜.sgPair a b,
        (𝒜.sgPairAlg a b).IsSWalk ⟨a, 𝒜.left_mem_sgPair a b⟩ ⟨c, hc⟩) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  -- `(a) → (b)`
  have ha_to_b : 𝒜.Absorbs 2 B →
      ∀ a ∉ B, ∀ b ∈ B,
        ∃ C : Set (𝒜.sgPair a b), IsNontrivial C ∧ (𝒜.sgPairAlg a b).Absorbs 2 C := by
    rintro ⟨hBsub, f, hf_clo, hf_abs⟩ a ha b hb
    let C : Set (𝒜.sgPair a b) := {x | x.1 ∈ B}
    obtain ⟨fE, hfE_term, hfE_eq⟩ :=
      termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b}) (FinAlg.mem_clone_iff.mp hf_clo)
    refine ⟨C, ⟨⟨⟨b, 𝒜.right_mem_sgPair a b⟩, hb⟩, fun hall =>
        ha (hall ▸ Set.mem_univ (⟨a, 𝒜.left_mem_sgPair a b⟩ : 𝒜.sgPair a b) :
          (⟨a, 𝒜.left_mem_sgPair a b⟩ : 𝒜.sgPair a b) ∈ C)⟩,
      fun s xs hxs => hBsub s (fun i => (xs i).1) hxs, fE, FinAlg.mem_clone_iff.mpr hfE_term,
      fun x hx => ?_⟩
    change (fE x).1 ∈ B
    rw [show (fE x).1 = f (fun i => (x i).1) from hfE_eq x]
    exact hf_abs (fun i => (x i).1) hx
  -- `(b) → (c)` by strong induction on `|Sg_𝒜(a, b)|`!
  have hb_to_c : (∀ a ∉ B, ∀ b ∈ B,
        ∃ C : Set (𝒜.sgPair a b), IsNontrivial C ∧ (𝒜.sgPairAlg a b).Absorbs 2 C) →
      ∀ a : A, ∀ b ∈ B, ∃ c ∈ B, ∃ hc : c ∈ 𝒜.sgPair a b,
        (𝒜.sgPairAlg a b).IsSWalk ⟨a, 𝒜.left_mem_sgPair a b⟩ ⟨c, hc⟩ := by
    intro hbcond
    have hind : ∀ (k : ℕ) (a : A) (b : A), b ∈ B →
        (Finset.univ.filter (· ∈ 𝒜.sgPair a b)).card ≤ k →
        ∃ c ∈ B, ∃ hc : c ∈ 𝒜.sgPair a b,
          (𝒜.sgPairAlg a b).IsSWalk ⟨a, 𝒜.left_mem_sgPair a b⟩ ⟨c, hc⟩ := by
      intro k
      induction k with
      | zero =>
        intro a b _ hle
        have hpos : 0 < (Finset.univ.filter (· ∈ 𝒜.sgPair a b)).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 𝒜.left_mem_sgPair a b⟩⟩
        omega
      | succ k ih =>
        intro a b hb hle
        by_cases ha : a ∈ B
        · exact ⟨a, ha, 𝒜.left_mem_sgPair a b, Relation.ReflTransGen.refl⟩
        · obtain ⟨C, hCnt, hC2⟩ := hbcond a ha b hb
          let ℰ := 𝒜.sgPairAlg a b
          have hℰid : ℰ.IsIdempotent := fun s x => Subtype.ext (hid s x.1)
          have hℰMT : ℰ.IsMinimalTaylor :=
            prop_MinimalVariety_restrict hid hMT (𝒜.sg_isSubuniverse {a, b})
          let aE : 𝒜.sgPair a b := ⟨a, 𝒜.left_mem_sgPair a b⟩
          let bE : 𝒜.sgPair a b := ⟨b, 𝒜.right_mem_sgPair a b⟩
          -- Move `b` into `C ∩ B` (0 or 1 `s`-step)!
          have hb'_ex : ∃ b' : 𝒜.sgPair a b, b' ∈ C ∧ b'.1 ∈ B := by
            by_cases hbC : bE ∈ C
            · exact ⟨bE, hbC, hb⟩
            · obtain ⟨b', hb'C, hb's, _⟩ := (prop_inside_abs hℰid hℰMT hCnt.1 hbC).1 hC2
              have hsA : 𝒜.IsSEdge b b'.1 :=
                (isSEdge_restrict_iff hid hMT (𝒜.sg_isSubuniverse {a, b}) bE b').mp hb's
              exact ⟨b', hb'C, hBsc b hb b'.1 hsA⟩
          obtain ⟨b', hb'C, hb'B⟩ := hb'_ex
          -- Move `a` into `C` (0 or 1 `s`-step)!
          have ha'_ex : ∃ a' : 𝒜.sgPair a b, a' ∈ C ∧ ℰ.IsSWalk aE a' := by
            by_cases haC : aE ∈ C
            · exact ⟨aE, haC, Relation.ReflTransGen.refl⟩
            · obtain ⟨a', ha'C, ha's, _⟩ := (prop_inside_abs hℰid hℰMT hCnt.1 haC).1 hC2
              exact ⟨a', ha'C, Relation.ReflTransGen.single ha's⟩
          obtain ⟨a', ha'C, hwalk_a⟩ := ha'_ex
          -- `Sg_𝒜(a', b') ⊆ Subtype.val '' C ⊂ Sg_𝒜(a, b)`, strictly smaller!
          have hsg_sub_C : 𝒜.sgPair a'.1 b'.1 ⊆ Subtype.val '' C := by
            have hC'sub : 𝒜.IsSubuniverse (Subtype.val '' C) := fun s xs hxs => by
              choose ys hys hyE using hxs
              refine ⟨ℰ.interp s ys, hC2.1 s ys hys, ?_⟩
              change 𝒜.interp s (fun i => (ys i).1) = 𝒜.interp s xs
              congr 1; funext i; exact hyE i
            exact 𝒜.sg_min hC'sub (by
              rintro z (hz | hz)
              · subst z; exact ⟨a', ha'C, rfl⟩
              · subst z; exact ⟨b', hb'C, rfl⟩)
          have hsg_sub : 𝒜.sgPair a'.1 b'.1 ⊆ 𝒜.sgPair a b := fun z hz => by
            obtain ⟨w, _, rfl⟩ := hsg_sub_C hz; exact w.2
          have hcard_lt : (Finset.univ.filter (· ∈ 𝒜.sgPair a'.1 b'.1)).card <
              (Finset.univ.filter (· ∈ 𝒜.sgPair a b)).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hsg_sub (Finset.mem_filter.mp hz).2⟩, fun heq => hCnt.2 ?_⟩
            ext z; simp only [Set.mem_univ, iff_true]
            have hz1 : z.1 ∈ Finset.univ.filter (· ∈ 𝒜.sgPair a b) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩
            rw [← heq] at hz1
            obtain ⟨w, hwC, hwE⟩ := hsg_sub_C (Finset.mem_filter.mp hz1).2
            exact Subtype.ext hwE ▸ hwC
          obtain ⟨c, hcB, hc_in, hwalk_sub⟩ := ih a'.1 b'.1 hb'B (by omega)
          -- Lift `hwalk_sub` from `Sg_𝒜(a', b')` into `ℰ = Sg_𝒜(a, b)`!
          have hlift_walk : ∀ (u v : 𝒜.sgPair a'.1 b'.1),
              (𝒜.sgPairAlg a'.1 b'.1).IsSWalk u v →
              ℰ.IsSWalk ⟨u.1, hsg_sub u.2⟩ ⟨v.1, hsg_sub v.2⟩ := by
            intro u v hw
            induction hw with
            | refl => exact Relation.ReflTransGen.refl
            | @tail b₁ b₂ _ hstep ihw =>
              have hsA : 𝒜.IsSEdge b₁.1 b₂.1 :=
                (isSEdge_restrict_iff hid hMT (𝒜.sg_isSubuniverse {a'.1, b'.1}) b₁ b₂).mp hstep
              have hsE : ℰ.IsSEdge ⟨b₁.1, hsg_sub b₁.2⟩ ⟨b₂.1, hsg_sub b₂.2⟩ :=
                (isSEdge_restrict_iff hid hMT (𝒜.sg_isSubuniverse {a, b})
                  ⟨b₁.1, hsg_sub b₁.2⟩ ⟨b₂.1, hsg_sub b₂.2⟩).mpr hsA
              exact Relation.ReflTransGen.tail ihw hsE
          have hwalk_from_a' := hlift_walk ⟨a'.1, 𝒜.left_mem_sgPair a'.1 b'.1⟩ ⟨c, hc_in⟩ hwalk_sub
          exact ⟨c, hcB, hsg_sub hc_in, hwalk_a.trans hwalk_from_a'⟩
    exact fun a b hb => hind (Fintype.card A) a b hb (Finset.card_le_univ _)
  -- `(c) → (a)`!
  have hc_to_a : (∀ a : A, ∀ b ∈ B, ∃ c ∈ B, ∃ hc : c ∈ 𝒜.sgPair a b,
        (𝒜.sgPairAlg a b).IsSWalk ⟨a, 𝒜.left_mem_sgPair a b⟩ ⟨c, hc⟩) →
      𝒜.Absorbs 2 B := by
    intro hwalk_all
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · refine ⟨fun sym a ha => (ha ⟨0, σ.arity_pos sym⟩).elim,
        fun a => a 0, 𝒜.clone.proj 0, fun a ha => ?_⟩
      rcases ha 0 1 (by decide) with h | h <;> exact h.elim
    · -- Let `X = {p : A × A | p.1 ∈ B ∨ p.2 ∈ B}` and `R ≤ 𝒜^X` be the binary clone operations.
      let X := {p : A × A // p.1 ∈ B ∨ p.2 ∈ B}
      have : Fintype X := Fintype.ofFinite X
      let eX : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
      let P := 𝒜.pow (Fin (Fintype.card X))
      have hPid : P.IsIdempotent := fun s x => funext fun i => hid s (x i)
      have hPMT : P.IsMinimalTaylor := prop_MinimalVariety_pow hid hMT (Fintype.card X)
      let R : Set (Fin (Fintype.card X) → A) :=
        {r | ∃ f : (Fin 2 → A) → A, f ∈ 𝒜.clone.ops 2 ∧
          r = fun i => f ![(eX i).1.1, (eX i).1.2]}
      have hRsub : P.IsSubuniverse R := by
        intro s rs hrs
        choose fs hfs_clo hfs_eq using hrs
        refine ⟨fun q => 𝒜.interp s (fun r => fs r q),
          𝒜.clone.comp (σ.arity_pos s) (by decide : 0 < 2) (𝒜.interp_mem_clone s) hfs_clo, ?_⟩
        funext i; change 𝒜.interp s (fun r => rs r i) = _
        congr 1; funext r; exact congrFun (hfs_eq r) i
      let ℛ := P.restrict R hRsub
      have hℛid : ℛ.IsIdempotent := fun s x => Subtype.ext (hPid s x.1)
      have hℛMT : ℛ.IsMinimalTaylor := prop_MinimalVariety_restrict hPid hPMT hRsub
      -- Suffices to show `∃ r ∈ R, ∀ i, r i ∈ B`!
      suffices hmeet : ∃ r ∈ R, ∀ i : Fin (Fintype.card X), r i ∈ B by
        obtain ⟨r, ⟨f, hf_clo, rfl⟩, hrB⟩ := hmeet
        have hf_abs : 𝒜.AbsorbsBy B f := by
          refine ⟨hf_clo, fun q hq => ?_⟩
          let p : X := ⟨(q 0, q 1), hq 0 1 (by decide)⟩
          have hmem : f ![(eX (eX.symm p)).1.1, (eX (eX.symm p)).1.2] ∈ B := hrB (eX.symm p)
          have heq : ![(eX (eX.symm p)).1.1, (eX (eX.symm p)).1.2] = q := by
            ext i; fin_cases i <;> simp [p]
          rwa [heq] at hmem
        exact ⟨thm_AbsIsSubuniv hid hMT ⟨2, f, hf_abs⟩, f, hf_abs⟩
      by_contra hno_meet
      push Not at hno_meet
      -- Maximize `Y : Finset (Fin (Fintype.card X))` with `∃ r ∈ R, ∀ y ∈ Y, r y ∈ B`!
      let goodY : Finset (Finset (Fin (Fintype.card X))) :=
        Finset.univ.filter fun Y => ∃ r ∈ R, ∀ y ∈ Y, r y ∈ B
      have hgoodY_ne : goodY.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun i => (eX i).1.1, ⟨fun q => q 0, 𝒜.clone.proj 0, rfl⟩,
          fun _ h => (Finset.notMem_empty _ h).elim⟩⟩⟩
      obtain ⟨Y, hY_mem, hY_max⟩ := Finset.exists_max_image goodY Finset.card hgoodY_ne
      obtain ⟨r₀, hr₀R, hr₀Y⟩ := (Finset.mem_filter.mp hY_mem).2
      have hY_ne_univ : Y ≠ Finset.univ := by
        intro huniv
        obtain ⟨i, hi⟩ := hno_meet r₀ hr₀R
        exact hi (hr₀Y i (huniv ▸ Finset.mem_univ i))
      -- Helper: for any `r ∈ R` and coordinate `x`, `r x ∈ Sg_𝒜((eX x).1.1, (eX x).1.2)`!
      have hproj_eq_sg : ∀ (x : Fin (Fintype.card X)) (a : A),
          (∃ r ∈ R, r x = a) ↔ a ∈ 𝒜.sgPair (eX x).1.1 (eX x).1.2 := by
        intro x a
        let gen : Fin 2 → A := ![(eX x).1.1, (eX x).1.2]
        have hrange : Set.range gen = {(eX x).1.1, (eX x).1.2} := by
          ext z; constructor
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp [gen]
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
        rw [𝒜.sgPair_eq_sg, ← hrange, 𝒜.mem_sg_range_iff (by decide : 0 < 2)]
        constructor
        · rintro ⟨r, ⟨f, hf_clo, rfl⟩, rfl⟩
          exact ⟨f, FinAlg.mem_clone_iff.mp hf_clo, rfl⟩
        · rintro ⟨f, hf_term, rfl⟩
          exact ⟨fun i => f ![(eX i).1.1, (eX i).1.2], ⟨f, FinAlg.mem_clone_iff.mpr hf_term, rfl⟩,
            rfl⟩
      -- Every `x ∉ Y` admits a finite `s`-walk of length `n ≥ 1` inside `proj_x R` from `r₀ x` to
      -- `B`!
      let GoodWalk (n : ℕ) : Prop :=
        ∃ (x : Fin (Fintype.card X)) (_ : x ∉ Y) (r : Fin (Fintype.card X) → A) (_ : r ∈ R)
          (_ : ∀ y ∈ Y, r y ∈ B) (w : Fin (n + 1) → A),
          w 0 = r x ∧ w (Fin.last n) ∈ B ∧
          (∀ j : Fin (n + 1), ∃ r' ∈ R, r' x = w j) ∧
          (∀ j : Fin n, 𝒜.IsSEdge (w (Fin.castSucc j)) (w j.succ))
      have hex_walk : ∃ n : ℕ, GoodWalk n := by
        have hx_ex : ∃ x : Fin (Fintype.card X), x ∉ Y := by
          by_contra hall; push Not at hall
          exact hY_ne_univ (Finset.eq_univ_of_forall hall)
        obtain ⟨x, hxY⟩ := hx_ex
        -- Pick `b_x ∈ B` among `(eX x).1.1, (eX x).1.2`, then walk inside `Sg_𝒜(r₀ x, b_x) ⊆
        -- Sg_𝒜(eX x)`!
        have hb_ex : ∃ bx ∈ B, bx ∈ 𝒜.sgPair (eX x).1.1 (eX x).1.2 := by
          rcases (eX x).2 with h1 | h2
          · exact ⟨(eX x).1.1, h1, 𝒜.left_mem_sgPair _ _⟩
          · exact ⟨(eX x).1.2, h2, 𝒜.right_mem_sgPair _ _⟩
        obtain ⟨bx, hbxB, hbxSg⟩ := hb_ex
        have hr₀x_sg : r₀ x ∈ 𝒜.sgPair (eX x).1.1 (eX x).1.2 := (hproj_eq_sg x _).mp ⟨r₀, hr₀R, rfl⟩
        have hsg_sub : 𝒜.sgPair (r₀ x) bx ⊆ 𝒜.sgPair (eX x).1.1 (eX x).1.2 :=
          𝒜.sg_min (𝒜.sg_isSubuniverse _) (by
            rintro z (hz | hz)
            · subst z; exact hr₀x_sg
            · subst z; exact hbxSg)
        obtain ⟨c, hcB, hc_in, hw⟩ := hwalk_all (r₀ x) bx hbxB
        -- Convert `Relation.ReflTransGen` walk to a finite `Fin (n + 1) → A`!
        have hconv : ∀ (u v : 𝒜.sgPair (r₀ x) bx),
            (𝒜.sgPairAlg (r₀ x) bx).IsSWalk u v →
            ∃ (n : ℕ) (w : Fin (n + 1) → A),
              w 0 = u.1 ∧ w (Fin.last n) = v.1 ∧
              (∀ j : Fin (n + 1), w j ∈ 𝒜.sgPair (r₀ x) bx) ∧
              (∀ j : Fin n, 𝒜.IsSEdge (w (Fin.castSucc j)) (w j.succ)) := by
          intro u v h
          induction h with
          | refl => exact ⟨0, fun _ => u.1, rfl, rfl, fun _ => u.2, fun j => Fin.elim0 j⟩
          | @tail b₁ b₂ _ hstep ih =>
            obtain ⟨n, w, hw0, hwl, hwin, hwe⟩ := ih
            have hsA : 𝒜.IsSEdge b₁.1 b₂.1 :=
              (isSEdge_restrict_iff hid hMT (𝒜.sg_isSubuniverse {r₀ x, bx}) b₁ b₂).mp hstep
            refine ⟨n + 1, Fin.snoc (α := fun _ => A) w b₂.1, by simp [hw0], by simp,
              fun j => Fin.lastCases (by simp [b₂.2]) (fun j' => by simp [hwin j']) j,
              fun j => Fin.lastCases ?_ (fun j' => ?_) j⟩
            · rw [Fin.snoc_castSucc, hwl, Fin.succ_last, Fin.snoc_last]; exact hsA
            · have heq : (Fin.castSucc j').succ = Fin.castSucc j'.succ := rfl
              rw [Fin.snoc_castSucc, heq, Fin.snoc_castSucc]; exact hwe j'
        obtain ⟨n, w, hw0, hwl, hwin, hwe⟩ := hconv _ _ hw
        exact ⟨n, x, hxY, r₀, hr₀R, hr₀Y, w, hw0, hwl.symm ▸ hcB,
          fun j => (hproj_eq_sg x _).mpr (hsg_sub (hwin j)), hwe⟩
      let n₀ := @Nat.find _ (Classical.decPred _) hex_walk
      obtain ⟨x, hxY, r, hrR, hrY, w, hw0, hwl, hwin, hwe⟩ :=
        @Nat.find_spec _ (Classical.decPred _) hex_walk
      have hn₀_pos : 0 < n₀ := by
        by_contra h0
        have hn0 : n₀ = 0 := by omega
        have hrxB : r x ∈ B := by
          rw [← hw0]; convert hwl using 1; congr 1; apply Fin.ext
          simp only [Fin.val_zero, Fin.val_last]; exact hn0.symm
        have hmem_ins : insert x Y ∈ goodY := Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hrR,
          fun y hy => by
            rcases Finset.mem_insert.mp hy with rfl | hyY
            · exact hrxB
            · exact hrY y hyY⟩
        have hle := hY_max (insert x Y) hmem_ins
        rw [Finset.card_insert_of_notMem hxY] at hle; omega
      let a₁ : A := w 0
      let a₂ : A := w ⟨1, by omega⟩
      have ha12_edge : 𝒜.IsSEdge a₁ a₂ := hwe ⟨0, hn₀_pos⟩
      have ha12_thin := (isSEdge_iff_thin hid hMT a₁ a₂).mp ha12_edge
      obtain ⟨ha12_ne, ha12_sub, t, ht_clo, htab, htba⟩ := ha12_thin
      -- Fix coordinate `x` of `ℛ` to `{a₁, a₂}` (`R₁₂`) and `{a₂}` (`R₂`)!
      let R₁₂ : Set R := {g | g.1 x = a₁ ∨ g.1 x = a₂}
      have hR₁₂sub : ℛ.IsSubuniverse R₁₂ := fun s gs hgs => ha12_sub s (fun i => (gs i).1 x) hgs
      let ℛ₁₂ := ℛ.restrict R₁₂ hR₁₂sub
      have hℛ₁₂id : ℛ₁₂.IsIdempotent := fun s g => Subtype.ext (hℛid s g.1)
      have hℛ₁₂MT : ℛ₁₂.IsMinimalTaylor := prop_MinimalVariety_restrict hℛid hℛMT hR₁₂sub
      let R₂ : Set R₁₂ := {g | g.1.1 x = a₂}
      have hR₂ne : R₂.Nonempty := by
        obtain ⟨g, hgR, hgx⟩ := hwin ⟨1, by omega⟩
        exact ⟨⟨⟨g, hgR⟩, Or.inr hgx⟩, hgx⟩
      have hR₂_abs2 : ℛ₁₂.Absorbs 2 R₂ := by
        let tP : (Fin 2 → Fin (Fintype.card X) → A) → Fin (Fintype.card X) → A :=
          fun xs i => t (fun j => xs j i)
        have htP_term : P.TermOp 2 tP :=
          FinAlg.termOp_pow_iff.mpr ⟨t, FinAlg.mem_clone_iff.mp ht_clo, fun _ _ => rfl⟩
        obtain ⟨tR, htR_term, htR_eq⟩ := termOp_restrict_spec hRsub htP_term
        obtain ⟨t12, ht12_term, ht12_eq⟩ := termOp_restrict_spec hR₁₂sub htR_term
        refine ⟨fun s gs hgs => by
          change 𝒜.interp s (fun i => (gs i).1.1 x) = a₂
          have : (fun i => (gs i).1.1 x) = fun _ => a₂ := funext hgs
          rw [this, hid s a₂], t12, FinAlg.mem_clone_iff.mpr ht12_term, fun gs hgs => ?_⟩
        change (t12 gs).1.1 x = a₂
        have heq1 : (t12 gs).1.1 x = t ![(gs 0).1.1 x, (gs 1).1.1 x] := by
          have h1 := congrFun (congrArg Subtype.val (ht12_eq gs)) x
          have h2 := congrFun (htR_eq (fun i => (gs i).1)) x
          rw [h1, h2]; change t (fun i => (gs i).1.1 x) = _
          congr 1; ext i; fin_cases i <;> rfl
        rw [heq1]
        have hta2 : t ![a₂, a₂] = a₂ :=
          (by congr 1; funext i; fin_cases i <;> rfl : t ![a₂, a₂] = t (fun _ => a₂)).trans
            ((FinAlg.mem_clone_iff.mp ht_clo).idempotent hid a₂)
        have h0 := (gs 0).2; have h1 := (gs 1).2
        rcases hgs 0 1 (by decide) with hg0 | hg1
        · change (gs 0).1.1 x = a₂ at hg0
          rcases h1 with h1a | h1b
          · rw [hg0, h1a]; exact htba
          · rw [hg0, h1b]; exact hta2
        · change (gs 1).1.1 x = a₂ at hg1
          rcases h0 with h0a | h0b
          · rw [hg1, h0a]; exact htab
          · rw [hg1, h0b]; exact hta2
      let r12 : R₁₂ := ⟨⟨r, hrR⟩, Or.inl hw0.symm⟩
      have hr12_not : r12 ∉ R₂ := fun h => ha12_ne (hw0.trans h)
      obtain ⟨g12, hg12_R2, hfg_edge, _⟩ :=
        (prop_inside_abs hℛ₁₂id hℛ₁₂MT hR₂ne hr12_not).1 hR₂_abs2
      let g : Fin (Fintype.card X) → A := g12.1.1
      have hgR : g ∈ R := g12.1.2
      have hgx : g x = a₂ := hg12_R2
      -- Projecting the thin `s`-edge `(r12, g12)` to any coordinate `y ∈ Y` gives `g y ∈ B`!
      have hgY : ∀ y ∈ Y, g y ∈ B := by
        intro y hy
        obtain ⟨_, hfg_sub, f12, hf12_clo, hfg_ab, hfg_ba⟩ :=
          (isSEdge_iff_thin hℛ₁₂id hℛ₁₂MT r12 g12).mp hfg_edge
        by_cases heqy : r y = g y
        · exact heqy ▸ hrY y hy
        · -- `{r y, g y}` is a subuniverse of `𝒜` and `f` acts as semilattice with top `g y`!
          obtain ⟨fR, hfR_term, hfR_eq⟩ :=
            FinAlg.termOp_of_restrict hR₁₂sub (FinAlg.mem_clone_iff.mp hf12_clo)
          obtain ⟨fP, hfP_term, hfP_eq⟩ := FinAlg.termOp_of_restrict hRsub hfR_term
          obtain ⟨fA, hfA_term, hfA_eq⟩ := FinAlg.termOp_pow_iff.mp hfP_term
          have hfy_ab : fA ![r y, g y] = g y := by
            have h1 := congrFun (congrArg Subtype.val (congrArg Subtype.val hfg_ab)) y
            have h2 := congrFun (congrArg Subtype.val (hfR_eq ![r12, g12])) y
            have h3 := congrFun (hfP_eq (fun i => (![r12, g12] i).1)) y
            rw [hfA_eq] at h3
            exact (by congr 1; funext i; fin_cases i <;> rfl :
              fA ![r y, g y] = fA fun j => (![r12, g12] j).1.1 y).trans
                (h3.symm.trans (h2.symm.trans h1))
          have hfy_ba : fA ![g y, r y] = g y := by
            have h1 := congrFun (congrArg Subtype.val (congrArg Subtype.val hfg_ba)) y
            have h2 := congrFun (congrArg Subtype.val (hfR_eq ![g12, r12])) y
            have h3 := congrFun (hfP_eq (fun i => (![g12, r12] i).1)) y
            rw [hfA_eq] at h3
            exact (by congr 1; funext i; fin_cases i <;> rfl :
              fA ![g y, r y] = fA fun j => (![g12, r12] j).1.1 y).trans
                (h3.symm.trans (h2.symm.trans h1))
          have hfy_sub : 𝒜.IsSubuniverse ({r y, g y} : Set A) := by
            intro sym zs hzs
            have hlift : ∀ i, ∃ u : R₁₂, (u = r12 ∨ u = g12) ∧ u.1.1 y = zs i := fun i => by
              rcases hzs i with h | h
              · exact ⟨r12, Or.inl rfl, h.symm⟩
              · exact ⟨g12, Or.inr rfl, h.symm⟩
            choose us hus_in hus_eq using hlift
            have hm := hfg_sub sym us hus_in
            have hval : (ℛ₁₂.interp sym us).1.1 y = 𝒜.interp sym zs := by
              change 𝒜.interp sym (fun i => (us i).1.1 y) = 𝒜.interp sym zs
              congr 1; funext i; exact hus_eq i
            rw [← hval]
            rcases hm with h | h <;> rw [h]
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hs_y : 𝒜.IsSEdge (r y) (g y) :=
            (isSEdge_iff_thin hid hMT (r y) (g y)).mpr
              ⟨heqy, hfy_sub, fA, FinAlg.mem_clone_iff.mpr hfA_term, hfy_ab, hfy_ba⟩
          exact hBsc (r y) (hrY y hy) (g y) hs_y
      -- Contradiction: either `n₀ = 1` contradicts maximality of `Y`, or `n₀ ≥ 2` contradicts
      -- minimality of `n₀`!
      by_cases hn1 : n₀ = 1
      · have hgxB : g x ∈ B := by
          rw [hgx]; convert hwl using 1; dsimp [a₂]; congr 1; apply Fin.ext
          simp only [Fin.val_last]; exact hn1.symm
        have hmem_ins : insert x Y ∈ goodY := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hgR,
          fun y hy => by
            rcases Finset.mem_insert.mp hy with rfl | hyY
            · exact hgxB
            · exact hgY y hyY⟩
        have hle := hY_max (insert x Y) hmem_ins
        rw [Finset.card_insert_of_notMem hxY] at hle; omega
      · have hshort : GoodWalk (n₀ - 1) := by
          let w' : Fin (n₀ - 1 + 1) → A := fun j => w ⟨j.1 + 1, by have := j.2; omega⟩
          refine ⟨x, hxY, g, hgR, hgY, w', hgx.symm, ?_, fun j => hwin _, fun j => ?_⟩
          · convert hwl using 1; dsimp [w']; congr 1; apply Fin.ext; dsimp; omega
          · exact hwe ⟨j.1 + 1, by have := j.2; omega⟩
        exact @Nat.find_min _ (Classical.decPred _) hex_walk (n₀ - 1) (by omega) hshort
  exact ⟨⟨ha_to_b, fun h => hc_to_a (hb_to_c h)⟩, ⟨hb_to_c, fun h => ha_to_b (hc_to_a h)⟩⟩

end

end Papers.arxiv_2104_11808
