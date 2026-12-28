# Sharp Wigner Bounds for Quadrics and Planar Convex Sets

Lean formalization of Ryan Kielhorn's Paper I and its supplement, *Wigner bounds for intersections of quadratic sublevels*.

Published article and supplement: [Zenodo v2, DOI 10.5281/zenodo.25699257](https://doi.org/10.5281/zenodo.25699257).

The results concern sharp Wigner localization for anisotropic quadrics, uniform bounds and instability for quadratic intersections, and planar convex localization and rigidity. The 48 numbered mathematical statements are indexed in [Coverage.tsv](docs/Coverage.tsv); this index names both main results and supporting formal declarations. The exact source module paths in that published index map to the flat, unchanged Lean modules through [source-map.tsv](docs/source-map.tsv). Five identical duplicate source occurrences have been deduplicated without changing module names or proof bytes.

The source archive attached to the published record had SHA-256 `f0adbb0046f77bd2e7ac963b385526d1ce5f9ffdfe13140ae914602d69395173`. Its unified, trust-zero Lean kernel replay covered 2,766 distinct project modules, 33,621 constants and 26,977 theorem declarations, with 136 identical declaration repetitions and no excluded declarations. Its transitive axiom audit reported only `propext`, `Classical.choice` and `Quot.sound`. The separate mapped audit in that archive checked the 264 distinct names mapped to the 48 numbered statements. The original native proof source files under `Proofs/` are preserved byte-for-byte. These historical replay and mapped-audit counts describe the published archive, not a new full replay of all 2,766 modules.

## Canonical statement configurations

The later independent Challenge and Solution adapters select genuine principal theorem endpoints from the 48 numbered article and supplement results and separately select necessary supporting theorems used to form literal definitions. The [canonical correspondence](docs/PalomarCoverage.json) lists 103 distinct principal native theorems and 30 formation target occurrences, representing 25 distinct native support theorems outside the 264-name published numbered-statement map. Across eleven configurations, 133 distinct canonical theorem names correspond to 128 distinct native theorem names. `HasContactGraph` remains an ordinary genuine definition in the statement dependency closure, rather than an additional comparator theorem. These counts describe formal interfaces, not a count of new mathematical results. The independently stated Challenges contain 133 intentional theorem proof placeholders. The Solution sources do not import the Challenges; they transport the actual proved native theorems to the canonical statements, keeping the intended mathematical hypotheses.

The eleven selected configurations each passed separate preparatory stock verification, including full recursive statement and ordinary dependency comparison and a fresh default Lean kernel check. Collectively these checks covered all 133 configured canonical theorem slots and 133 corresponding native theorem audit slots using only the three standard axioms, and all 133 genuine direct native proof references. These are 266 ordered audit occurrences, not 266 distinct new mathematical results. Official Palomar full mechanical preflight, including the separately required second kernel, and registry acceptance are distinct and are not claimed here.

Intentional Challenge proof-placeholder warnings and nonfatal source diagnostics occurred; warning-free execution is not claimed. No official preflight success, editorial review, or registry acceptance is claimed by this source package.

## Build environment

The package pins Lean `4.37.1` (release commit `6be762c4573d467cf3159beda61a8e74cc269a36`) and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, with the nine public dependencies locked in `lake-manifest.json`. Install the pinned Lean toolchain and use the standard Lake dependency and Mathlib cache workflow. Build the proof library with `lake build WignerPaperIProofs`. The original source checksums and order are in [Proofs/sources.sha256](Proofs/sources.sha256) and [docs/order.txt](docs/order.txt). From the `Proofs` directory, `sha256sum -c sources.sha256` checks the proof source bytes. No compiled artifacts are distributed here.

## Author contribution and AI disclosure

Ryan Kielhorn directed the project, selected the research questions and coordinated the work; his direct contribution to mathematical derivations was limited. OpenAI GPT agents, principally GPT-6.3 Astra and GPT-6.2 Astra, developed the mathematics, proofs and Lean formalizations, reviewed one another's arguments, compared prior work and conducted formal checks. ChatGPT prepared and revised the article and supplement. This disclosure follows the published article; the correspondence between mathematics and Lean remains subject to review.

## License and attribution

The original material is attributed to Ryan Kielhorn and distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), as in the published record. The later canonical statement and proof-transport adapters and their metadata are derived from the published source, with separate compiler-compatible supporting proof and definition spelling. See [NOTICE.CC-BY-4.0](NOTICE.CC-BY-4.0) for the attribution and modification notice. The adapted Cotlar–Stein formalization in `Proofs/PaperOneCotlarStein.lean` is by Joris Roos and remains under the Apache License, Version 2.0. See [LICENSE](LICENSE), [LICENSE.CotlarStein](LICENSE.CotlarStein) and [NOTICE.CotlarStein](NOTICE.CotlarStein). Public Lean and Mathlib dependencies are obtained separately under their respective licenses.
