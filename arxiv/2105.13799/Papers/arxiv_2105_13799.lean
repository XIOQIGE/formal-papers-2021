module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar J. Faqir, Eric C. Kerrigan,
   "Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model
   predictive control", arXiv:2105.13799 (v1), https://arxiv.org/abs/2105.13799. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13799.MeshAndNorms
public import Papers.arxiv_2105_13799.Preliminaries
public import Papers.arxiv_2105_13799.MinimumIUT
public import Papers.arxiv_2105_13799.OnlineTriggering
public import Papers.arxiv_2105_13799.OnlineTriggeringExamples
public import Papers.arxiv_2105_13799.ConstraintTightening
public import Papers.arxiv_2105_13799.IterativeTightening
public import Papers.arxiv_2105_13799.LinearExample
public import Papers.arxiv_2105_13799.RobotArmExample

/-!
# Inaccuracy Matters: Accounting for Solution Accuracy in Event-Triggered NMPC

Umbrella module re-exporting all nine modules of the Lean 4 formalization of Omar J. Faqir and
Eric C. Kerrigan, *"Inaccuracy matters: accounting for solution accuracy in event-triggered
nonlinear model predictive control"* (`arXiv:2105.13799v1`), under standard Lean axioms.
-/
