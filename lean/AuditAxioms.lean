import HyperCutIdentifiability

open Lean

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let audited := [
    ``HyperCut.reflect_mobius,
    ``HyperCut.eval_reflect,
    ``HyperCut.sparsity_at,
    ``HyperCut.reflection_sparsity,
    ``HyperCut.sparse_cut_ambiguity,
    ``HyperCut.reflection_l1,
    ``HyperCut.intervalDP_sound,
    ``HyperCut.intervalDP_separation,
    ``HyperCut.delta_walsh,
    ``HyperCut.walsh_delta_even,
    ``HyperCut.walsh_cut_even,
    ``HyperCut.walsh_cut_sign,
    ``HyperCut.walsh_marginal,
    ``HyperCut.walsh_marginal_nonneg]
  for decl in audited do
    let axioms := (← collectAxioms decl).qsort Name.lt |>.toList
    logInfo m!"'{decl}' depends on axioms: {axioms}"
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      logError m!"'{decl}' uses disallowed axioms: {unexpected}"
  let source ← IO.FS.readFile "HyperCutIdentifiability.lean"
  if source.contains "sorry" then
    logError "HyperCutIdentifiability.lean contains `sorry`"
