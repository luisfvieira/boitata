<p align="center">
  <img src="docs/logo.jpg" alt="Boitatá logo: a fire serpent around the Ethereum diamond" width="240">
</p>

# Boitatá

**English** · [Português](README.pt-BR.md)

<p align="center">
  <img src="logo.jpg" alt="Boitatá logo" width="300">
</p>

Property-based testing (QuickCheck style) for Solidity contracts, with a formal semantics in
Rocq and an interpreter extracted to Haskell.

Boitatá is the fire serpent of Brazilian folklore that protects the fields. The command is
`boitata`, without the accent.

You write what must hold in Solidity, as `invariant_*` and `property_*` functions. Boitatá
generates transaction sequences with several actors, ether transfers, clock advances and an
attacker contract that looks for reentrancy. It runs the sequences on an interpreter proved
correct with respect to the formal semantics and checks the properties after every step. A
failure becomes a minimal counterexample, which can be exported as a Foundry test.

```solidity
contract SavingsTest {
    ISavings public immutable savings;

    constructor(ISavings s) {
        savings = s;
    }

    /// The vault holds at least what it owes the actors.
    function invariant_solvent() public view returns (bool) { ... }

    /// Withdrawing more never costs a smaller fee.
    function property_feeMonotonic(uint256 a, uint256 b) public view returns (bool) { ... }
}
```

The command line currently reports in Portuguese ("FALHOU" means "FAILED"):

```text
$ boitata test Savings.sol
  OK      SavingsTest[ISavings=Savings]  (2000 sequências, 23378 passos, 32% sem sucesso)
  FALHOU  SavingsTest[ISavings=SavingsReentrant]
          invariante quebrado: SavingsTest.invariant_solvent()
          contraexemplo com 5 passos (...):
            1. ator1 → BoitataAttacker(boitataAttacker).arm_withdraw()  ⇒ ok
            ...
```

Contracts are written in **MiniSol**, the subset of Solidity 0.8.x with a formal semantics. It
has value types, `string`, tuples, `mapping`, arrays, structs, enums, file-level declarations,
modifiers, events, custom errors, ether, external calls, `try`/`catch` and `keccak256`.
Inheritance, `import`, libraries and `new` are left out.

## Documentation

The documentation is in Portuguese.

- [**Tutorial**](docs/tutorial/): properties in Solidity with the command line and, in the second
  part, the typed EDSL and the Haskell API.
- [**Results report**](docs/RELATORIO.md): what was built, what is proved, fidelity to `solc`,
  performance and the comparison with Echidna, Medusa and Foundry.
- [**MiniSol specification**](docs/semantica/minisol.tex): grammar, types, restrictions and
  operational semantics (`make -C docs/semantica` builds the PDF).
- [**Plan**](docs/PLANO.md) and [**decisions**](docs/decisoes/) (ADRs).
- [**Changelog**](CHANGELOG.md): what was implemented in each version.

## Status

Phases F0 to F13 of the [plan](docs/PLANO.md) are complete: all of the MiniSol in the
specification is in the Rocq core.
- **Formalization.** The syntax, typing, type checker, elaboration, relational semantics and
  interpreter are in Rocq, with the required theorems proved without axioms: soundness and
  completeness of the interpreter, determinism, type safety, correctness of the type checker and
  of the elaboration, and revert atomicity.
- **Fidelity.** It is checked against `solc` 0.8.39 and the EVM, with both the legacy and via-IR
  code generators, by the corpus, the execution tests and continuous differential testing in CI.
- **Performance.** The extracted interpreter runs about 159,000 transactions per second.
- **Case studies.** In the case studies (a commit-reveal BlackJack, an ERC-20, a bank and an
  ERC-4626 vault), Boitatá finds all 14 planted bugs.
- **Comparison.** With about 116k calls per campaign and 10 seeds, Boitatá on `main` found
  all 140 bug-variant campaigns, Medusa 138, Foundry 131 and Echidna 111; on 332 mutants,
  Medusa killed 104, Boitatá 102, Foundry 101 and Echidna 85
  ([results](experiments/RESULTADOS.md)).

The GitHub Action ([`action.yml`](action.yml)) downloads the release binary matching the action's
version. The latest release is `v0.3.0`, with all of MiniSol. The release binary is for Linux
x86_64; on other platforms, Boitatá is built from source.

## Toolchain

Versions pinned in [ADR 0001](docs/decisoes/0001-toolchain.md): Rocq 9.1 + QuickChick 2.2.0,
GHC 9.10.3, cabal 3.16.1.0, Foundry (stable) with solc 0.8.39.

To install everything under `$HOME`, without sudo (about 6 GB):

```sh
scripts/setup-toolchain.sh           # or: haskell | rocq | solidity | experiments
eval $(opam env --switch=solpbt)
```

## Build and usage

```sh
make -C coq                          # proofs + extraction to hs/solpbt-core/extracted/
cabal build boitata
alias boitata="$(cabal list-bin boitata)"
boitata test examples tests/pbt       # runs the campaigns; --help lists the options
(cd case-studies && boitata test)     # case studies, with the directory's boitata.toml
```

The extracted code is generated, not versioned and never edited by hand
([ADR 0002](docs/decisoes/0002-extracao.md)).

## Tests

```sh
make -C coq qc                       # QuickChick tests
cabal test all                       # Haskell tests (after make)
cabal bench solpbt-core-bench        # M1 checkpoint benchmark (ADR 0003)
(cd ci/smoke && forge test)          # Solidity toolchain smoke test
scripts/check-corpus.py              # MiniSol corpus, examples and tutorial against solc 0.8.39
tests/semantica/run-both.sh          # execution facts of the semantics (legacy and via-IR)
scripts/check-edsl-ill-typed.py      # ill-typed EDSL programs do not compile
scripts/check-pretty.py              # printed Solidity on solc and the EVM
scripts/check-pbt-export.py          # counterexamples exported by the PBT engine, on the EVM
scripts/check-difftest.py            # differential testing: interpreter × solc + EVM
experiments/run.py prepare           # F11c experiments (see experiments/README.md)
make -C docs/semantica               # specification as PDF
```

## Layout

| Directory | Contents |
|-----------|----------|
| `coq/` | Source of truth: syntax, typing, semantics, interpreter, elaboration, Keccak-256, theorems (table in section 3 of the plan), extraction (`Extract.v`, `ExtrSolPbt.v`), QuickChick (`qc/`) |
| `hs/solpbt-core/` | Extracted code + execution API (`SolPbt.Core.World`) + benchmark |
| `hs/solpbt-edsl/` | Typed EDSL: MiniSol contracts in Haskell, checked at compile time |
| `hs/solpbt-syntax/` | MiniSol parser and pretty-printer |
| `hs/solpbt-pbt/` | PBT engine: generators, sequence execution, generated attacker, shrinking, reports, export to Foundry |
| `hs/solpbt-cli/` | `boitata` executable: command line, `boitata.toml` and NatSpec |
| `hs/solpbt-difftest/` | Differential testing (CI only): random cases exported as Foundry tests |
| `hs/solpbt-experiments/` | Mutator and harness for the other tools (`solpbt-exp`, F11c) |
| `hs/solpbt-tutorial/` | The tutorial's Haskell code and the tests that check the tutorial |
| `examples/` | Example MiniSol contracts, with test contracts |
| `case-studies/` | Case studies (BlackJack, ERC-20, Bank, ERC-4626): correct version, bug variants and test contract |
| `experiments/` | Mutants and comparison with Echidna, Medusa and Foundry: driver, results (CSV) and report |
| `tests/minisol/` | MiniSol corpus: accepted and rejected cases, with the rule identifier |
| `tests/semantica/` | Execution facts of the semantics, confirmed on the EVM (Foundry) |
| `tests/pbt/`, `tests/cli/` | Engine and CLI cases, and the exported counterexamples |
| `ci/smoke/` | Foundry smoke-test project (solc + forge) |
| `docs/` | Tutorial, report, MiniSol specification in LaTeX, plan and decisions (ADRs) |

## License

Boitatá is distributed under the [Apache License 2.0](LICENSE) (see also [`NOTICE`](NOTICE)). The
example Solidity contracts (`examples/`, `case-studies/` and the tutorial) carry
`SPDX-License-Identifier: MIT`, so they can be copied into other projects without the Apache 2.0
conditions.
