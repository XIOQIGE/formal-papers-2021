# MatchKAT: An Algebraic Foundation For Match-Action (`arXiv:2102.07374`)

A complete Lean 4 (`v4.36.0`) formalization of Xiang Long, *MatchKAT: An Algebraic Foundation For Match-Action* (`arXiv:2102.07374v1`), covering match expressions, MatchKAT syntax and packet-filtering semantics, finite-domain NetKAT and packet-history semantics, bidirectional semantics-preserving translations between MatchKAT and `dup`-free NetKAT, soundness and completeness, the appendix linear-bounded automaton encoding, and `PSPACE`-completeness of equivalence checking for MatchKAT and binary-valued `dup`-free NetKAT.

## Source & Attribution

- **Title**: *MatchKAT: An Algebraic Foundation For Match-Action*
- **Author(s)**: Xiang Long
- **Copyright**: Xiang Long
- **Source**: https://arxiv.org/abs/2102.07374 (`arXiv:2102.07374v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2102_07374.lean` — Root export module re-exporting all 12 submodules.
- `Papers/arxiv_2102_07374/MatchExpr.lean` — Match expressions (`E_n`), width and well-formedness, Figure 2 equational axioms, word semantics, soundness, and Example 1.
- `Papers/arxiv_2102_07374/MatchExprComplete.lean` — Disjunctive normal form completeness, quotient Boolean algebra `MatchExprQuot`, co-NP counterexample characterization, and Example 2.
- `Papers/arxiv_2102_07374/MatchKAT.lean` — MatchKAT syntax, packet-filtering semantics, equational theory (including `PA-MOD-MOD`), soundness, and counterexample witnesses for two literal source formulations.
- `Papers/arxiv_2102_07374/MatchKATComplete.lean` — Direct completeness of MatchKAT via reduced-form normal forms, `MatchKATQuot`, Examples 3–6, and Section 3.4 priority match-action tables (`priorityTable`).
- `Papers/arxiv_2102_07374/NetKAT.lean` — Finite-domain NetKAT syntax, packet histories and Kleisli semantics (Definition 7), `dup`-free head-set invariance, equational axioms, soundness, and Example 8.
- `Papers/arxiv_2102_07374/Translations.lean` — Bidirectional translations `⌈·⌉` (`matchKATToNetKAT`) and `⌊·⌋` (`netkatToMatchKAT` / `binaryNetKATToMatchKAT`), Theorems 9, 10, and 13, Lemmas 11 and 12, and completeness of `dup`-free binary NetKAT.
- `Papers/arxiv_2102_07374/LBA.lean` — Appendix linear-bounded automaton encoding (`lbaExpr`, `α · β* · γ`), exact acceptance equivalence (`lba_accepts_iff_not_equiv_bot`), and polynomial AST-size bound (`lbaExpr_astSize_le`).
- `Papers/arxiv_2102_07374/ComplexityEncoding.lean` — Prefix-order bit-string encodings for MatchKAT and binary-valued `dup`-free NetKAT instances (`MatchKATEquivProblem`, `DupFreeNetKATEquivProblem`) and polynomial-time well-formedness checkers.
- `Papers/arxiv_2102_07374/ComplexityReductions.lean` — Polynomial-time translations establishing mutual polynomial-time reducibility between `MatchKATEquivProblem` and `DupFreeNetKATEquivProblem`.
- `Papers/arxiv_2102_07374/ComplexityNFA.lean` — Polynomial-time bottom-up Thompson NFA compiler `compileNFA` and exact reachability semantics (`compileNFA_spec`).
- `Papers/arxiv_2102_07374/ComplexityPSPACE.lean` — Savitch reachability proof that `DupFreeNetKATEquivProblem` and `MatchKATEquivProblem` lie in `PSPACE`.
- `Papers/arxiv_2102_07374/ComplexityHardness.lean` — Polynomial-time reduction from `AndOrNCLᶜ` to `DupFreeNetKATEquivProblem`, Theorem 14 (`matchKAT_equiv_pspaceComplete`), Corollary 15 (`dupFreeNetKAT_equiv_pspaceComplete`), and concrete non-vacuity witnesses.

## Paper-to-Lean Coverage

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2102_07374.*`) | Notes |
|---|---|---|
| Section 2.2, Fig. 1–2 (`main.tex:179-279`) | `MatchExpr`, `MatchExprEquiv`, `matchExpr_sound_and_complete`, `instBooleanAlgebraMatchExprQuot` | Syntax, axioms, soundness, DNF completeness, Boolean algebra quotient |
| Example 1 (`main.tex:281-285`) | `example_top_eval` | Universal match expression `⊤_n` evaluates to `{0, 1}^n` |
| Example 2 (`main.tex:298-324`) | `dupWordExprInter`, `dupWordExprCompl`, `example_dupWord_eval` | Compact match expression for `{ww \| w ∈ {0,1}^n}` |
| Section 3.1–3.2 (`main.tex:350-427`) | `MatchKAT`, `evalMatchKAT`, `MatchKATEquiv`, `MatchKATEquiv.sound`, `MatchKATEquiv.complete` | Syntax, packet-filtering semantics, axioms (with `PA-MOD-MOD`), direct completeness |
| Example 3 (`main.tex:392-398`) | `example_netkat_derived_axioms` | Derived NetKAT-style test/modification laws from MatchKAT axioms |
| Example 4 (`main.tex:443-446`) | `exampleDirectAssign6`, `example_direct_assign` | Direct assignment of binary value `6` (`110`) to bits 2–4 |
| Example 5 (`main.tex:449-462`) | `exampleCopyBits`, `example_indirect_copy` | Indirect copy of bits 1–3 into bits 4–6 |
| Example 6 (`main.tex:470-485`) | `incRange`, `bitsVal`, `example_incRange_spec` | Binary increment modulo `2^k` on a contiguous bit range |
| Section 3.4 (`main.tex:487-541`) | `priorityTable`, `priorityTable_eval` | First-match priority match-action table semantics |
| Section 4.1–4.2, Def. 7 (`main.tex:572-651`) | `PacketHistory`, `hdSet`, `NetKATTest`, `NetKAT`, `evalNetKAT`, `NetKATEquiv`, `NetKATEquiv.sound` | Finite-domain NetKAT syntax, Kleisli history semantics, axioms, soundness |
| Example 8 (`main.tex:653-660`) | `exampleNetKATPolicy`, `example_netkat_policy` | Three-field forwarding policy with `dup` history recording |
| Theorem 9 (`main.tex:695-697`) | `matchKATToNetKAT`, `thm_matchkat_to_netkat` | `⟦e⟧(P) = ⋃_{π ∈ P} hd[⟦⌈e⌉⟧(π :: ⟨⟩)]` |
| Theorem 10 (`main.tex:740-742`) | `netkatToMatchKAT`, `thm_netkat_to_matchkat`, `thm_netkat_to_matchkat_binary` | `hd[⟦e⟧(h)] = ⟦⌊e⌋⟧({hd(h)})` for general multi-bit fields and binary fields |
| Lemma 11 (`main.tex:775-777`, `880-900`) | `lem_to_from_lemma` | Semantic round-trip `⟦e⟧ = ⟦⌊⌈e⌉⌋⟧` |
| Lemma 12 (`main.tex:779-782`, `901-926`) | `lem_to_preserves_equiv` | Syntactic equivalence preservation `e ≡ e' ↔ ⌈e⌉ ≡ ⌈e'⌉` |
| Theorem 13 (`main.tex:786-789`) | `thm_soundness_and_completeness`, `dupFreeNetKAT_sound_and_complete` | Soundness and completeness of MatchKAT, and of `dup`-free NetKAT formalized for binary-valued (`Bool`) fields rather than general multi-bit finite-domain schemas |
| Theorem 14 (`main.tex:808-811`, `927-980`) | `matchKAT_equiv_pspaceComplete`, `matchKATEquiv_mem_PSPACE`, `matchKATEquiv_pspaceHard` | `PSPACE`-completeness of deciding MatchKAT equivalence |
| Corollary 15 (`main.tex:827-829`) | `dupFreeNetKAT_equiv_pspaceComplete`, `dupFreeNetKATEquiv_mem_PSPACE`, `dupFreeNetKATEquiv_pspaceHard` | `PSPACE`-completeness of deciding `dup`-free NetKAT equivalence, formalized for binary-valued (`Bool`) fields rather than general multi-bit finite-domain schemas |
| Appendix LBA encoding (`main.tex:927-980`) | `LBA`, `lbaExpr`, `lba_accepts_iff_not_equiv_bot`, `lbaExpr_astSize_le` | Exact LBA simulation `α · β* · γ` and polynomial AST-size bound |
| Non-vacuity witnesses | `witness_matchKATEquiv_yes`, `witness_matchKATEquiv_no`, `witness_lba_accepts`, `witness_lba_rejects` | Concrete nontrivial positive and negative instances of MatchKAT equivalence and LBA acceptance |

## Formalization Notes

Two small discrepancies in the source preprint (`arXiv:2102.07374v1`, `main.tex`) were identified during formalization, verified via compiling counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and repaired so that every downstream theorem holds unconditionally; a third note documents the field-domain specialization used for `dup`-free NetKAT completeness and Corollary 15:

1. **Omitted idempotent/overwrite axiom `PA-MOD-MOD` in Section 3.1 (`main.tex:380-385`, `arXiv:2102.07374v1`).**
   Section 3.1 lists four packet-algebra axioms (`PA-MOD-MOD-COMM`, `PA-MOD-FILTER-COMM`, `PA-MOD-FILTER`, `PA-FILTER-MOD`) and omits the same-index overwrite axiom `i ← k · i ← k' ≡ i ← k'` (corresponding to NetKAT's `PA-MOD-MOD` from Anderson et al. (2014); Section 4.1 at `main.tex:595` cites Anderson et al. (2014) for NetKAT's packet-algebra axioms rather than listing `PA-MOD-MOD` explicitly). Without this axiom, the 4-axiom relation `MatchKATEquivLiteral` is strictly incomplete for every packet width `n > 0` and Lemma 12 fails: `0 ← 0 · 0 ← 1` and `0 ← 1` have identical semantics and equivalent NetKAT translations, yet are separated by a sound model `literalCountermodel` of `MatchKATEquivLiteral` that interprets assignments `i ← k` as bit tests `⟪i ≃ k⟫`, sequential composition `·` as set intersection, and Kleene star `*` as `Set.univ` (evaluating `0 ← 0 · 0 ← 1` to `∅` and `0 ← 1` to `⟪0 ≃ 1⟫`).
   - Public counterexamples: `Papers.arxiv_2102_07374.literal_incompleteness_counterexample` (`MatchKAT.lean`) and `Papers.arxiv_2102_07374.literal_lemma12_counterexample` (`Translations.lean`).
   - Repair: `MatchKATEquiv` includes the standard constructor `pa_mod_mod`, under which soundness (`MatchKATEquiv.sound`), direct completeness (`MatchKATEquiv.complete`), Lemma 12 (`lem_to_preserves_equiv`), and Theorem 13 (`thm_soundness_and_completeness`) all hold unconditionally.

2. **Complementation semantics in Section 3.2 (`main.tex:415`, `arXiv:2102.07374v1`).**
   Section 3.2 writes `⟦p̄⟧(P) = Pk \ ⟦p⟧(P)` rather than restricting the complement to the input packet set `P`, i.e., `P \ ⟦a⟧(P) = P ∩ ⟪ā⟫` for a test `a ∈ E_n`. On `P = ∅`, the literal formula `literalComplEval` gives `⟦⊥̄⟧(∅) = Pk ≠ ∅ = ⟦⊤⟧(∅)`, violating soundness of the Boolean complement axiom `⊥̄ ≡ ⊤`.
   - Public counterexample: `Papers.arxiv_2102_07374.literal_compl_semantics_counterexample` (`MatchKAT.lean`).
   - Repair: `evalMatchKAT` defines test filtering uniformly as `P ∩ a.evalFin n`, which satisfies `evalMatchKAT_test_compl` (`⟦ā⟧(P) = P \ ⟦a⟧(P)`) and agrees with the paper's Kleene algebra with tests and NetKAT semantics throughout Sections 3–5.

3. **Binary-valued (`Bool`) field specialization for `dupFreeNetKAT_sound_and_complete` and Corollary 15.**
   While `NetKAT` and Theorem 10 (`thm_netkat_to_matchkat`) are formalized for general multi-bit finite-domain NetKAT schemas (`Val : Fin m → Type` with bit-widths `w : Fin m → ℕ`), `dupFreeNetKAT_sound_and_complete` (`Translations.lean`) and Corollary 15 (`dupFreeNetKAT_equiv_pspaceComplete`, `dupFreeNetKATEquiv_mem_PSPACE`, and `dupFreeNetKATEquiv_pspaceHard` in `ComplexityHardness.lean` / `ComplexityPSPACE.lean`) are formalized for binary-valued (`Bool`) `dup`-free NetKAT fields (`Val := fun _ : Fin width => Bool`) rather than general multi-bit finite-domain NetKAT schemas. This matches the image of the translation `⌈·⌉` in Section 5; note that `PSPACE`-hardness for binary fields is at least as strong as for general finite-domain schemas, and general multi-bit schemas reduce semantically to MatchKAT via Theorem 10.

## Upstream Reuse

The `PSPACE`-completeness proofs in `ComplexityEncoding.lean`, `ComplexityReductions.lean`, `ComplexityNFA.lean`, `ComplexityPSPACE.lean`, and `ComplexityHardness.lean` build directly on upstream `Cslib` and `CslibFrontier` complexity theory machinery:

- `Cslib.Complexity.PSPACE`, `Cslib.Complexity.PSPACEHard`, `Cslib.Complexity.PSPACEComplete`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.ComputableInPolyTime`, `Cslib.Complexity.ComputableInPolySpace`
- `Cslib.Complexity.NCL.AndOrNCL_pspaceHard` (combined with `Cslib.Complexity.PolyTimeHard.compl` and `Cslib.Complexity.compl_mem_PSPACE` to obtain `PSPACE`-hardness via complement of AND/OR Nondeterministic Constraint Logic reachability)
- `Cslib.Reachability.exists_polyBounded_space_savitch` and `Cslib.Complexity.setOf_exists_mem_PSPACE` (for Savitch's theorem and co-PSPACE/PSPACE upper bounds on NFA non-equivalence)
- `Cslib.PrefixParser.append_injective` (for prefix-free syntax-token encodings)
