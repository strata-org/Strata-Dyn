/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Req
public import StrataDyn.ContractSem.Interp
public import StrataDyn.ContractSem.Outcome
public import StrataDyn.ContractSem.Step
public import StrataDyn.ContractSem.Clause
public import StrataDyn.ContractSem.Allowed
public import StrataDyn.ContractSem.Calls
public import StrataDyn.ContractSem.Cover
public import StrataDyn.ContractSem.Link
public import StrataDyn.ContractSem.Eval
public import StrataDyn.ContractSem.Agree
public import StrataDyn.ContractSem.AgreeProps
public import StrataDyn.ContractSem.Free
public import StrataDyn.ContractSem.FreeProps
public import StrataDyn.ContractSem.Coverage
public import StrataDyn.ContractSem.Models
public import StrataDyn.ContractSem.ModelsProps

/-!
# The contract semantics of Dyn

One step relation over one activation of one function, under an interpretation, with what a
call does as a parameter:

* `ContractSem/Req`: the relation's requests, the machine's and the logical ones, and a machine rule's
  tree read as one over them;
* `ContractSem/Interp`: an interpretation: carriers, rules, an allocator, locations, logical services;
* `ContractSem/Outcome`: how a run ends, its sites and causes, and obligations;
* `ContractSem/Step`: configurations and the step relation;
* `ContractSem/Clause`: the value of a contract region, and what a clause means;
* `ContractSem/Allowed`: a contract's precondition and the completions it allows;
* `ContractSem/Calls`: the call readings, by body for a transparent set and by contract otherwise, and the
  activations a root reaches;
* `ContractSem/Cover`: safety coverage between two systems of runs;
* `ContractSem/Link`: obligations, the whole program, the modular reading and the link theorem;
* `ContractSem/Eval`: evaluation: equations for the deterministic step's arms that proofs over runs
  use, deterministic runs, a region's value from its runs, and the steps of a choice, a bind and a
  havoc of the state;
* `ContractSem/Agree`: when a machine rule and a reading of it agree, as a rule or as a logical
  reading; `ContractSem/AgreeProps`: their properties;
* `ContractSem/Free`: the types whose values hold no handle; `ContractSem/FreeProps`: their
  properties;
* `ContractSem/Coverage`: the algebra of coverage;
* `ContractSem/Models`: an environment's theory, its models, and verdicts over a family of models;
  `ContractSem/ModelsProps`: their properties.

`ContractSem/Simulation` (one activation simulated by another, and the lift to the whole program)
and `ContractSem/ModelsSim` (verdicts carried through such a simulation) are imported on their own.
-/
