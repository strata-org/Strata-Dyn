# StrataDyn

StrataDyn is a Lean 4 package for **Dyn**, a typed SSA intermediate representation of
[Strata](https://github.com/strata-org/Strata). A language's environment declares Dyn's types
and instructions, and a front end, such as the Python front end, translates its programs into
Dyn modules. The package is built on [StrataDDM](https://github.com/strata-org/Strata-DDM),
the Dialect Definition Mechanism, and on Strata. It imports nothing from any front end.

[`docs/Dyn.md`](./docs/Dyn.md) is the Dyn reference.

## Building and testing

From the repository root:

```bash
lake build    # the StrataDyn library, the compile-time tests and strataDynRecheck
lake test     # the runtime tests in StrataDynTestExtra/
```

In a Brazil workspace, `brazil-build release` runs both.

The compile-time tests in `StrataDynTest/` run when Lake elaborates them, so a failing
`#guard` is a build error. `lake test` runs `StrataDynTestMain`, which runs each file of
`StrataDynTestExtra/`.

## Layout

```
.
├── StrataDyn/                  # The Dyn IR (namespace Strata.Dyn)
│   ├── IR.lean, Base.lean      # The IR and the base environment
│   ├── Env/, DSL/              # Environments and the `environment` command
│   ├── Build.lean, Build/      # The builder and its typed emitter
│   ├── WF*.lean, Dom*.lean     # The well-formedness checker and dominance
│   ├── DDM.lean, DDMRead.lean  # The printer and the reader of the text form
│   ├── RefToReg*.lean          # Ref-to-reg, which promotes cells to SSA values
│   ├── Canonical*.lean         # The canonical form of a function
│   ├── Cases*.lean, Demote*.lean  # Case lowering and demotion
│   ├── Exec.lean, Exec/        # The semantics: rules, tables, runs and proofs about them
│   ├── Core/                   # The translation of Dyn types to Strata.Core, and Core's target environment
│   ├── Lower.lean, Lower/      # From a module to Core's form, and the Core program it becomes
│   ├── ContractSem*.lean, ContractSem/  # The contract semantics
│   ├── Verify/                 # Strata's verifier on a run, and the properties a proved run claims
│   ├── Loops*.lean, Attr.lean, …  # Loops, function attributes, names, traversals, proofs
│   └── Examples/While/         # The While language, the running example of docs/Dyn.md
├── StrataDynTest/              # Compile-time tests (built with lake build)
├── StrataDynTestExtra/         # Runtime tests (run with lake test)
├── StrataDynTestMain.lean      # Test driver for StrataDynTestExtra/
├── StrataDynRecheck.lean       # strataDynRecheck: rechecks the tables of one built module
├── docs/Dyn.md                 # The Dyn reference
├── AGENTS.md                   # Guide for AI agents working in this package
├── lakefile.toml
├── lean-toolchain
└── lake-manifest.json
```

## Security

See [CONTRIBUTING](CONTRIBUTING.md#security-issue-notifications) for more information.

## License

The contents of this repository are licensed under the terms of either
the Apache-2.0 or MIT license, at your choice. See
[LICENSE-APACHE](LICENSE-APACHE) and [LICENSE-MIT](LICENSE-MIT) for
details of the two licenses.
