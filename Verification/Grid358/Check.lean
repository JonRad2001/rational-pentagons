import Grid358

set_option pp.funBinderTypes true
set_option pp.letVarTypes true

#print Grid358.V
#print Grid358.dot
#print Grid358.sq
#print Grid358.n
#print Grid358.Cycle
#print Grid358.Induced
#print Grid358.JN
#print Grid358.Mirror
#print Grid358.thirds
#print Grid358.over33

#check Grid358.thirds_checked
#check Grid358.over33_checked
#check Grid358.jn_minimum
#check Grid358.mirror_minimum

#print axioms Grid358.thirds_checked
#print axioms Grid358.over33_checked
#print axioms Grid358.jn_minimum
#print axioms Grid358.mirror_minimum

open Lean in
run_cmd do
  for n in [``Grid358.thirds_checked, ``Grid358.over33_checked,
      ``Grid358.jn_minimum, ``Grid358.mirror_minimum] do
    for a in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {n}"
  logInfo "PASS. Four theorem dependency lists checked."
