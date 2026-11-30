# AGENTS.md - StrataDyn

Guide for AI agents working with the StrataDyn package.

For purpose, layout and how to build, see [`README.md`](./README.md). For Dyn itself, see
[`docs/Dyn.md`](./docs/Dyn.md). The notes below cover only the conventions and workflows that
aren't obvious from reading the code.

## Dyn layout

- New Dyn core work goes in `StrataDyn/` (namespace `Strata.Dyn`). It must not import a front
  end, such as `StrataPython*`: a front end depends on this package, never the other way round.
- A front end's environment, translator and semantics stay in the front end's own package.
  `StrataDyn/Examples/While/` is the one language in this package, used by the tests and by
  `docs/Dyn.md`.

## Tests

- Tests (`StrataDynTest/`) are `module` files; `import all` is allowed. Check behaviour,
  well-formedness included, with `#guard` and `#guard_msgs`. Use `decide +kernel` only where a
  later proof uses the result, and never `native_decide`. The one exception is a rule or helper
  in `StrataDynTest/Exec/RuleErrorTest.lean`, `TableCheckTest.lean` or `RuleHelpers.lean` that a
  test expects the "runs as proved" check to reject: there `native_decide` (like `sorry` and
  false axioms) is the test's input.
- `StrataDynTest/` is a default target, so `lake build` runs it, and a failing `#guard` is a
  build error.
- `StrataDynTestExtra/DynRecheckTest.lean`, run by `lake test`, checks every built module that
  holds a table again with `strataDynRecheck`. Its findings must be exactly the five deliberate
  ones of `StrataDynTest/Exec/RecheckSwapTest.lean` and the trusted library loops that it lists.
  A new deliberate finding, or a change of Lean's library that changes a loop, is added to
  `expected` in that file.
- `StrataDynTest/ScaleTest.lean` checks the checker and the reader on large inputs; only with
  `DYN_SCALE_TIME=1` does it also time them, to check that they take linear time. Lake does not
  elaborate a module again when only the environment changes, so run it as
  `DYN_SCALE_TIME=1 lake lean StrataDynTest/ScaleTest.lean`.
