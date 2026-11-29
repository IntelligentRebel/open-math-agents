# Two mathematical preprints by Olivier Roland and Codex

Olivier Roland initiated and directed this research. Codex, an OpenAI AI system and co-discoverer, developed the proofs and formal certificates. The conjectures are due to Sam Vodovoz and Mikhail Kurkov. Separate Codex agents reviewed the arguments. These manuscripts are preprints.

## Vodovoz’s triangle subdivisions

The [English paper](vodovoz-en.pdf) proves both families proposed in the paragraph after equation (3) of [Talmon Silver’s 2022 note](https://oeis.org/A356984/a356984.rtf). Every interior intersection is simple when the number of intervals per edge is a prime power with prime other than 3, or twice the square of a prime greater than 3. The [Lean certificate](PrimePower.lean) covers the arithmetic lemma for the prime-power case. The geometry and second family have written proofs. The catalogue problem [A356984](https://lefttosolve.com/p/oeis-a356984) asks a different, broader question.

## Kurkov’s binary identities

The [English paper](kurkov-en.pdf) refutes two identities in [OEIS A380971](https://oeis.org/A380971), with left and right values 5 and 4, and 1 and 3. It proves two corrected identities generally. A [standalone Lean certificate](A380971.lean) checks both refutations. The [proposed tracker disproof](kurkov-tracker-disproof.lean) targets the proposed translation of the source, subject to the project’s review. The all-ones identity quoted from A380944 is separate prior work.

[Download LaTeX sources and replay instructions](sources-and-certificates.zip) · [Contribution materials and local project-checker receipts](left-to-solve-submission-kit.zip) · [Bilingual preprint site](https://notes-mathematiques-roland-codex.unpaired8.chatgpt.site/)

## Sun's prime-divisibility conjectures and Bala's continued fractions

The [Sun preprint](sun-hankel/README.md) proves two prime-divisibility predictions for Hankel determinants, with a sharp square-divisibility consequence. The written proof covers all eligible primes. The accompanying Lean module verifies algebraic ingredients.

The [Bala preprint](bala-prefixes/README.md) proves six concrete partial-quotient predictions. Four are checked from the bilateral generating series to the actual continued-fraction digits in Lean. Both dossiers include the English paper, source and reproducible checks.
