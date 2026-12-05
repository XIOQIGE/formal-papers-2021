module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioana Leustean, Bogdan Macovei, "DELP:
   Dynamic Epistemic Logic for Security Protocols", arXiv:2109.05599,
   https://arxiv.org/abs/2109.05599. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05599.ProtocolCalculus

import Mathlib.Data.Set.Insert

/-!
# Needham–Schroeder Symmetric Key Protocol Verification (Section 5)

This module formalizes Section 5 (`main.tex:761-893`) of `arXiv:2109.05599`: the specification
of the first three rounds of the Needham–Schroeder symmetric key protocol as a DELP theory
`nsTheory` (replacing the four Lean 3 `axiom` declarations `NSinit`, `NS₁AtoS`, `NS₂StoA`,
`NS₃AtoB` at `main.tex:790-839` with explicit theory membership `nsTheory ... ⊆ Γ`, matching the
paper's description at `main.tex:123` "we defined the Needham–Schroeder authentication protocol as
a theory in DELP" and using strictly standard Lean axioms), together with **Lemma 4**
(`secv_imp_knowledge`), **Theorem 3** (`a_knows_kab`), **Theorem 4** (`b_knows_kab`), and
consistency / non-triviality proofs for `nsTheory`.

## Main definitions

- `Papers.arxiv_2109_05599.nsInitForm`: initial knowledge specification (`main.tex:790-794`).
- `Papers.arxiv_2109_05599.ns1AtoSForm`: round 1 (`A → S`, `main.tex:808-809`).
- `Papers.arxiv_2109_05599.ns2StoAForm`: round 2 (`S → A`, `main.tex:820-824`).
- `Papers.arxiv_2109_05599.ns3AtoBForm`: round 3 (`A → B`, `main.tex:837-838`).
- `Papers.arxiv_2109_05599.nsTheory`: the Needham–Schroeder DELP theory collecting the four
  protocol specification formulas.

## Main results

- `Papers.arxiv_2109_05599.secv_imp_knowledge`: **Lemma 4** (`main.tex:843-855`).
- `Papers.arxiv_2109_05599.a_knows_kab`: **Theorem 3** (`main.tex:858-873`), proving that
  agent `A` knows the communication key `K_{ab}` between `A` and `B`.
- `Papers.arxiv_2109_05599.b_knows_kab`: **Theorem 4** (`main.tex:876-890`), proving that
  agent `B` knows the communication key `K_{ab}` between `A` and `B`.
- `Papers.arxiv_2109_05599.ab_know_kab`: combined common-secret corollary (`main.tex:892`).
- `Papers.arxiv_2109_05599.nsTheory_consistent` and `nsTheory_nontrivial`: consistency and
  non-triviality of `nsTheory` (showing unrelated messages are not derivable).
-/

public section

namespace Papers.arxiv_2109_05599

section ProtocolSpec

variable {σ : ℕ}

/-- Initial knowledge formula `NSinit` (`main.tex:783-794`). -/
abbrev nsInitForm (A B S Na Kab Kas Kbs : ProtoMessage σ) : ProtoForm σ :=
  .and (.know A (.and (.mesg Na) (.mesg (Kas.keys A S))))
    (.and (.know S (.and (.mesg (Kas.keys A S))
        (.and (.mesg (Kbs.keys B S)) (.mesg (Kab.keys A B)))))
      (.know B (.mesg (Kbs.keys B S))))

/-- Round 1 formula `NS₁AtoS` (`main.tex:804-810`): `[send A][recv S](@Na)`. -/
abbrev ns1AtoSForm (A S Na : ProtoMessage σ) : ProtoForm σ :=
  .prog (.send A) (.prog (.recv S) (.mesg Na))

/-- Round 2 formula `NS₂StoA` (`main.tex:816-824`): `S → A` encrypted reply. -/
abbrev ns2StoAForm (A B S Na Kab Kas Kbs : ProtoMessage σ) : ProtoForm σ :=
  .prog (.send S) (.prog (.recv A)
    (.and (.mesg (Na.encr Kas))
      (.and (.mesg ((Kab.keys A B).encr Kas))
        (.mesg (((Kab.keys A B).encr Kbs).encr Kas)))))

/-- Round 3 formula `NS₃AtoB` (`main.tex:834-839`): `A → B` forwarded encrypted ticket. -/
abbrev ns3AtoBForm (A B Kab Kbs : ProtoMessage σ) : ProtoForm σ :=
  .prog (.send A) (.prog (.recv B) (.mesg ((Kab.keys A B).encr Kbs)))

/-- The Needham–Schroeder protocol theory in DELP (`main.tex:123, 790-839`), containing the
initial knowledge formula and rounds 1–3. -/
def nsTheory (A B S Na Kab Kas Kbs : ProtoMessage σ) : ProtoCtx σ :=
  {nsInitForm A B S Na Kab Kas Kbs,
   ns1AtoSForm A S Na,
   ns2StoAForm A B S Na Kab Kas Kbs,
   ns3AtoBForm A B Kab Kbs}

/-- Membership of `nsInitForm` in `nsTheory`. -/
theorem nsInitForm_mem_nsTheory (A B S Na Kab Kas Kbs : ProtoMessage σ) :
    nsInitForm A B S Na Kab Kas Kbs ∈ nsTheory A B S Na Kab Kas Kbs :=
  Set.mem_insert _ _

/-- Membership of `ns1AtoSForm` in `nsTheory`. -/
theorem ns1AtoSForm_mem_nsTheory (A B S Na Kab Kas Kbs : ProtoMessage σ) :
    ns1AtoSForm A S Na ∈ nsTheory A B S Na Kab Kas Kbs :=
  Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- Membership of `ns2StoAForm` in `nsTheory`. -/
theorem ns2StoAForm_mem_nsTheory (A B S Na Kab Kas Kbs : ProtoMessage σ) :
    ns2StoAForm A B S Na Kab Kas Kbs ∈ nsTheory A B S Na Kab Kas Kbs :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

/-- Membership of `ns3AtoBForm` in `nsTheory`. -/
theorem ns3AtoBForm_mem_nsTheory (A B S Na Kab Kas Kbs : ProtoMessage σ) :
    ns3AtoBForm A B Kab Kbs ∈ nsTheory A B S Na Kab Kas Kbs :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))

/-- Derivation of `NSinit` from any context extending `nsTheory`. -/
theorem nsInit {Γ : ProtoCtx σ} {A B S Na Kab Kas Kbs : ProtoMessage σ}
    (hΓ : nsTheory A B S Na Kab Kas Kbs ⊆ Γ) :
    ProtoProof σ Γ (nsInitForm A B S Na Kab Kas Kbs) :=
  .ax (hΓ (nsInitForm_mem_nsTheory A B S Na Kab Kas Kbs))

/-- Derivation of `NS₁AtoS` from any context extending `nsTheory`. -/
theorem ns1AtoS {Γ : ProtoCtx σ} {A B S Na Kab Kas Kbs : ProtoMessage σ}
    (hΓ : nsTheory A B S Na Kab Kas Kbs ⊆ Γ) :
    ProtoProof σ Γ (ns1AtoSForm A S Na) :=
  .ax (hΓ (ns1AtoSForm_mem_nsTheory A B S Na Kab Kas Kbs))

/-- Derivation of `NS₂StoA` from any context extending `nsTheory`. -/
theorem ns2StoA {Γ : ProtoCtx σ} {A B S Na Kab Kas Kbs : ProtoMessage σ}
    (hΓ : nsTheory A B S Na Kab Kas Kbs ⊆ Γ) :
    ProtoProof σ Γ (ns2StoAForm A B S Na Kab Kas Kbs) :=
  .ax (hΓ (ns2StoAForm_mem_nsTheory A B S Na Kab Kas Kbs))

/-- Derivation of `NS₃AtoB` from any context extending `nsTheory`. -/
theorem ns3AtoB {Γ : ProtoCtx σ} {A B S Na Kab Kas Kbs : ProtoMessage σ}
    (hΓ : nsTheory A B S Na Kab Kas Kbs ⊆ Γ) :
    ProtoProof σ Γ (ns3AtoBForm A B Kab Kbs) :=
  .ax (hΓ (ns3AtoBForm_mem_nsTheory A B S Na Kab Kas Kbs))

end ProtocolSpec

/-! ### Section 5.2: Verifying Security Properties of Needham–Schroeder -/

/-- **Lemma 4 (`main.tex:843-855`, `secv_imp_knowledge`)**: If `Γ ⊢ [send_i][recv_j]φ`, then
`Γ ⊢ K_j φ`. -/
theorem secv_imp_knowledge (σ : ℕ) {Γ : ProtoCtx σ} {i j : ProtoMessage σ} {φ : ProtoForm σ}
    (h : ProtoProof σ Γ (.prog (.send i) (.prog (.recv j) φ))) :
    ProtoProof σ Γ (.know j φ) :=
  .mp .knowreceivef (.mp .ktruth (.mp .knowsendf h))

/-- Helper derivation `A_knows_Kas` (`main.tex:870`): from `NSinit`, agent `A` knows `K_{as}`. -/
theorem a_knows_kas (σ : ℕ) {Γ : ProtoCtx σ} {A B S Na Kab Kas Kbs : ProtoMessage σ}
    (hΓ : nsTheory A B S Na Kab Kas Kbs ⊆ Γ) :
    ProtoProof σ Γ (.know A (.mesg (Kas.keys A S))) :=
  .kgen (.andRight (.mp .ktruth (.andLeft (nsInit hΓ))))

/-- Helper derivation `A_knows_Kab_encrypted_Kas` (`main.tex:871`): from `NS₂StoA`, agent `A`
knows `{key_{K_{ab}}(A, B)}_{K_{as}}`. -/
theorem a_knows_kab_encrypted_kas (σ : ℕ) {Γ : ProtoCtx σ} {A B S Na Kab Kas Kbs : ProtoMessage σ}
    (hΓ : nsTheory A B S Na Kab Kas Kbs ⊆ Γ) :
    ProtoProof σ Γ (.know A (.mesg ((Kab.keys A B).encr Kas))) :=
  .kgen (.andLeft (.andRight (.mp .ktruth (secv_imp_knowledge σ (ns2StoA hΓ)))))

/-- Helper derivation `B_knows_Kbs` (`main.tex:887`): from `NSinit`, agent `B` knows `K_{bs}`. -/
theorem b_knows_kbs (σ : ℕ) {Γ : ProtoCtx σ} {A B S Na Kab Kas Kbs : ProtoMessage σ}
    (hΓ : nsTheory A B S Na Kab Kas Kbs ⊆ Γ) :
    ProtoProof σ Γ (.know B (.mesg (Kbs.keys B S))) :=
  .andRight (.andRight (nsInit hΓ))

/-- **Theorem 3 (`main.tex:858-873`, `A_knows_Kab`)**: In the Needham–Schroeder protocol theory,
agent `A` knows the communication key `K_{ab}` between `A` and `B`. -/
theorem a_knows_kab (σ : ℕ) {Γ : ProtoCtx σ} {A B S Na Kab Kas Kbs : ProtoMessage σ}
    (hΓ : nsTheory A B S Na Kab Kas Kbs ⊆ Γ) :
    ProtoProof σ Γ (.know A (.mesg (Kab.keys A B))) :=
  .kgen (.mp .pdtruth (.mp .honestyright
    (.andIntro (.mp .ktruth (a_knows_kas σ hΓ))
      (.mp .ktruth (a_knows_kab_encrypted_kas σ hΓ)))))

/-- **Theorem 4 (`main.tex:876-890`, `B_knows_Kab`)**: In the Needham–Schroeder protocol theory,
agent `B` knows the communication key `K_{ab}` between `A` and `B`. -/
theorem b_knows_kab (σ : ℕ) {Γ : ProtoCtx σ} {A B S Na Kab Kas Kbs : ProtoMessage σ}
    (hΓ : nsTheory A B S Na Kab Kas Kbs ⊆ Γ) :
    ProtoProof σ Γ (.know B (.mesg (Kab.keys A B))) :=
  .kgen (.mp .pdtruth (.mp .honestyright
    (.andIntro (.mp .ktruth (b_knows_kbs σ hΓ))
      (.mp .ktruth (secv_imp_knowledge σ (ns3AtoB hΓ))))))

/-- Common-secret corollary (`main.tex:892`): in the Needham–Schroeder protocol theory, both `A`
and `B` know the communication key `K_{ab}` between `A` and `B`. -/
theorem ab_know_kab (σ : ℕ) {Γ : ProtoCtx σ} {A B S Na Kab Kas Kbs : ProtoMessage σ}
    (hΓ : nsTheory A B S Na Kab Kas Kbs ⊆ Γ) :
    ProtoProof σ Γ (.and (.know A (.mesg (Kab.keys A B))) (.know B (.mesg (Kab.keys A B)))) :=
  .andIntro (a_knows_kab σ hΓ) (b_knows_kab σ hΓ)

/-! ### Consistency and Non-Triviality of the Needham–Schroeder Theory -/

/-- **Consistency (non-vacuity) of `nsTheory`**: for every choice of protocol parameters, the
Needham–Schroeder DELP theory does not derive falsum `botm`. -/
theorem nsTheory_consistent (σ : ℕ) (A B S Na Kab Kas Kbs : ProtoMessage σ) :
    ¬ ProtoProof σ (nsTheory A B S Na Kab Kas Kbs) .botm := by
  intro hbot
  let E : ProtoEval σ :=
    { atomVal := fun _ ↦ False
      msgVal := Set.univ
      honesty_closed := fun _ _ _ _ _ _ ↦ trivial }
  have hΓ : ∀ ψ ∈ nsTheory A B S Na Kab Kas Kbs, E.eval ψ := by
    intro ψ hψ
    rcases hψ with rfl | rfl | rfl | rfl
    · simp only [ProtoEval.eval_and, ProtoEval.eval_know, ProtoEval.eval_mesg]
      exact ⟨⟨trivial, trivial⟩, ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩⟩
    · simp only [ProtoEval.eval_prog, ProtoEval.eval_mesg]
      exact trivial
    · simp only [ProtoEval.eval_and, ProtoEval.eval_prog, ProtoEval.eval_mesg]
      exact ⟨trivial, ⟨trivial, trivial⟩⟩
    · simp only [ProtoEval.eval_prog, ProtoEval.eval_mesg]
      exact trivial
  exact (ProtoEval.eval_botm E).mp (protoProof_sound_eval E hΓ hbot)

private def avoidsSecret : ProtoMessage 8 → Prop
  | .null x => x ≠ 7
  | .encr m _ => avoidsSecret m
  | .nonc _ | .keys _ _ _ | .decr _ _ | .tupl _ _ => True

/-- **Non-triviality of `nsTheory`**: on concrete distinct symbols `A = 0, B = 1, S = 2, Na = 3,
Kab = 4, Kas = 5, Kbs = 6` in `σ = 8`, `nsTheory` proves that `A` and `B` know `Kab.keys A B`
while **not** proving that `A` knows an unrelated secret message `null 7`. -/
theorem nsTheory_nontrivial :
    ProtoProof 8
      (nsTheory (.null 0) (.null 1) (.null 2) (.null 3) (.null 4) (.null 5) (.null 6))
      (.know (.null 0) (.mesg ((.null 4 : ProtoMessage 8).keys (.null 0) (.null 1)))) ∧
    ProtoProof 8
      (nsTheory (.null 0) (.null 1) (.null 2) (.null 3) (.null 4) (.null 5) (.null 6))
      (.know (.null 1) (.mesg ((.null 4 : ProtoMessage 8).keys (.null 0) (.null 1)))) ∧
    ¬ ProtoProof 8
      (nsTheory (.null 0) (.null 1) (.null 2) (.null 3) (.null 4) (.null 5) (.null 6))
      (.know (.null 0) (.mesg (.null 7))) := by
  let T : ProtoCtx 8 :=
    nsTheory (.null 0) (.null 1) (.null 2) (.null 3) (.null 4) (.null 5) (.null 6)
  refine ⟨a_knows_kab 8 (Set.Subset.refl T), b_knows_kab 8 (Set.Subset.refl T), ?_⟩
  intro hsec
  let E : ProtoEval 8 :=
    { atomVal := fun _ ↦ False
      msgVal := {m | avoidsSecret m}
      honesty_closed := fun _ _ _ _ _ hm ↦ hm }
  have hΓ : ∀ ψ ∈ T, E.eval ψ := by
    intro ψ hψ
    rcases hψ with rfl | rfl | rfl | rfl
    · simp only [ProtoEval.eval_and, ProtoEval.eval_know, ProtoEval.eval_mesg]
      exact ⟨⟨by change (3 : Fin 8) ≠ 7; decide, trivial⟩,
        ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩⟩
    · simp only [ProtoEval.eval_prog, ProtoEval.eval_mesg]
      change (3 : Fin 8) ≠ 7
      decide
    · simp only [ProtoEval.eval_and, ProtoEval.eval_prog, ProtoEval.eval_mesg]
      exact ⟨by change (3 : Fin 8) ≠ 7; decide, ⟨trivial, trivial⟩⟩
    · simp only [ProtoEval.eval_prog, ProtoEval.eval_mesg]
      exact trivial
  have h7 : (ProtoMessage.null 7 : ProtoMessage 8) ∈ E.msgVal := by
    simpa only [ProtoEval.eval_know, ProtoEval.eval_mesg] using protoProof_sound_eval E hΓ hsec
  exact h7 rfl

end Papers.arxiv_2109_05599
