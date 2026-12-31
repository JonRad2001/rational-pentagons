import SourceQuestions

-- Display the public types without opening any project namespace.
set_option pp.funBinderTypes true
set_option pp.letVarTypes true

#check SourceQuestions.bau_johnson_noble_q3
#check SourceQuestions.brouwer_joe_noble_c2
#check SourceQuestions.joe_noble_q2
#check SourceQuestions.joe_noble_q3
#check SourceQuestions.metric_adj
#check SourceQuestions.no_edge_of_irrational_sq
#check SourceQuestions.reflection_formula
#check SourceQuestions.reflection_twice_odd
#check SourceQuestions.example_22
#check SourceQuestions.least_denominator_22

#print axioms SourceQuestions.bau_johnson_noble_q3
#print axioms SourceQuestions.brouwer_joe_noble_c2
#print axioms SourceQuestions.joe_noble_q2
#print axioms SourceQuestions.joe_noble_q3
#print axioms SourceQuestions.metric_adj
#print axioms SourceQuestions.no_edge_of_irrational_sq
#print axioms SourceQuestions.reflection_formula
#print axioms SourceQuestions.reflection_twice_odd
#print axioms SourceQuestions.example_22
#print axioms SourceQuestions.least_denominator_22

-- Check direct constants in elaborated types (including implicit arguments).
-- The proof bodies may and do use results of the project.
open Lean in
run_cmd do
  let env ← getEnv
  let names := [``SourceQuestions.bau_johnson_noble_q3, ``SourceQuestions.brouwer_joe_noble_c2,
    ``SourceQuestions.joe_noble_q2, ``SourceQuestions.joe_noble_q3,
    ``SourceQuestions.metric_adj, ``SourceQuestions.no_edge_of_irrational_sq,
    ``SourceQuestions.reflection_formula, ``SourceQuestions.reflection_twice_odd,
    ``SourceQuestions.example_22, ``SourceQuestions.least_denominator_22]
  for n in names do
    let info ← getConstInfo n
    for c in info.type.getUsedConstants do
      let some i := env.getModuleIdxFor? c | throwError "No module found for {c}"
      let origin := env.header.moduleNames[i.toNat]!
      unless [`Init, `Lean, `Std, `Mathlib].contains origin.getRoot ||
          origin == `Batteries.Classes.RatCast do
        throwError "Type of {n} uses {c} from {origin}"
    for a in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Undeclared dependency of {n} on axiom {a}"
  logInfo m!"PASS. Checked type origins and axiom dependencies of {names.length} theorems."
