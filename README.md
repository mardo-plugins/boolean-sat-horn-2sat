# Boolean Logic Studio

Solve a formula, inspect a contradiction, or reduce a switching function in a Markdown note. Mardo 1.2.8+ · API v1 · MIT · offline · no permissions or default shortcuts.

```sh
mardo plugin install mardo.boolean-sat-horn-2sat
```

For a local checkout, run `mardo plugin install ./boolean-sat-horn-2sat` from the repository root. Place the caret inside a `sat`, `cnf`, or `kmap` fence and open **View → Command Palette**. Search for **Boolean Logic**.

| Command | What you get |
| --- | --- |
| Solve and minimize | Verified model or conflict, truth table through six variables, minimum SOP for two through six and a Gray map for two through four |
| Count models | Exact #SAT count for a completed search, including free variables |
| Show implications | Directed binary-clause graph with SCC IDs and both contradictory paths when present |

Expand **SVG 1.1 source** or **DIMACS CNF source** to select and copy the text. Escape closes the snapshot. Commands leave the document untouched.

## Try a formula

```sat
(a & b) | (!c -> d) <-> e
```

This formula has **16 models**. Variables are case-sensitive ASCII identifiers. Use `0` and `1` for constants. In decreasing precedence, the operators are `!`, `&` / `NAND`, `^`, `|` / `NOR`, `->`, `<->`. Implication associates right. Word aliases include `NOT`, `AND`, `XOR`, `OR` and `IFF`. Use `#` for comments outside DIMACS.

An empty formula has no clauses and is satisfiable. With no variables it has one model, the empty assignment. An empty clause `()` is false. Between operands, `v` means OR, so `(x v !x)` admits both values of `x`. You can still use `v` as a variable.

Existing CNF stays intact. Other expressions use linear-size Tseitin gates with exactly one auxiliary assignment per satisfying input. Every solver checks its model against the clauses, and the studio also evaluates the original expression.

## Trace a contradiction

```cnf
c Three variables, five clauses
p cnf 3 5
1 2 0
-2 3 0
-3 1 0
-1 2 0
-1 -2 0
```

[The implication graph](examples/implications.svg) shows `x1 → x2 → ¬x1` and `¬x1 → x2 → x3 → x1`. A signed integer names a literal. Each zero ends one clause, even across line breaks. A lone zero is an empty clause.

## Minimize a truth table

```kmap
vars: a b c d
ones: 0 1 2 4 5 7 8 9 10 14
dc: 6 11
```

![Four-variable Gray map with three selected implicants](examples/karnaugh.svg)

The first variable is the most significant bit. A formula uses first appearance unless you provide `vars:`. An explicit `ones:` list requires `vars:` and excludes all other rows from the original on-set. Optional `dc:` rows affect only the relaxed cover. Here it is `!a & b | c & !d | !b & !c`, changing only row 6. The exact SOP still matches all 16 original rows.

Quine–McCluskey enumerates primes. A factored Petrick product minimizes the number of terms, then literals. The engine reparses the printed SOP and checks every required row. Matching tabs join wrap-around groups.

## Limits and verification

- Binary CNF uses iterative Tarjan SCCs. Horn clauses use occurrence counters to derive the least model. Both take linear time. General CNF uses DPLL with two watched literals and Jeroslow–Wang branching. Counting disables pure-literal elimination to preserve multiplicity.
- Editor limits are 4,096 UTF-16 units per block, 512 input variables and 4,096 DPLL nodes with a 22 ms search budget. A stopped search reports **UNKNOWN** and supplies no partial count. If minimization times out, the solver results and truth table remain available. Implication diagrams allow 1–12 variables and up to 96 clauses.
- `lib/analyze.js` exports `analyze(source, {count, limit})`. The library uses signed one-based literals, Boolean arrays in input order and BigInt model counts.
- Run `npm test` for Node or `bash test/verify.sh` on macOS for both engines, both working directories, byte comparisons, XML checks and timings. No dependency installation is needed. The 2,680 seeded cases include exhaustive oracles through ten variables and an independent small-map cost check. Benchmarks run 500 solves per algorithm, 200 minimizations and 50 drawings.
