# Two remarks on truthful cake sharing without blocking

A short note (3 December 2026) on the two-agent cake sharing model of
X. Bei, X. Lu and W. Suksompong, *Truthful cake sharing* (Social Choice and Welfare 64 (2025),
309-343; arXiv:2112.05632).

- **Theorem 1.** For every budget in (0,1), no truthful and position oblivious mechanism for two
  agents without blocking has a positive egalitarian ratio. Theorem 6.2 of the paper proves this
  with Pareto optimality as an extra assumption, and its conclusion asks whether that assumption is
  needed.
- **Theorem 2.** A symmetric truthful rule with a small budget that gives both agents positive
  utility in every instance cannot be position oblivious. Whether such a rule exists at all,
  without position obliviousness, is MathOverflow question 373657 and remains open.

## Files

| File | Content |
|---|---|
| `cake-sharing-note.pdf` | the note, with full proofs |
| `cake-sharing-note.tex` | LaTeX source |
| `lean/lemmas.lean` | Lemma 3 (exact absorption) and Lemma 4 (universal capacity) |
| `lean/lemmas_null_overlap.lean` | the same lemmas for pieces that touch on a null set, with the hypotheses restricted to admissible sets |
| `lean/induction_cores.lean` | the induction of Theorem 1 and Steps 4-5 of Theorem 2, with the set lemmas as hypotheses |

The Lean files were checked with Lean 4.33.1 and Mathlib (`lake env lean <file>` inside a Mathlib
project). Steps 1-3 of the proof of Theorem 2 are not formalised.

## Provenance

The arguments were found with an AI system (Claude) and then checked as described in the last
section of the note: the partial Lean formalisation above, an independent line-by-line
read-through, and SAT tests on small finite analogues. The literature after 2022 was not searched
exhaustively for Theorem 1. Corrections are welcome.
