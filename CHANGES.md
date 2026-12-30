# Versions and changes

## Stages

- **Pre-Draft.** A text that was proposed and that the working group has not approved yet.
- **Draft Specification.** The basis of all further work. It can change. Each change is listed here with its date.
- **Approved Specification.** It does not change. A correction is a new version with a new number.

[GOVERNANCE.md](GOVERNANCE.md) says how a version gets from one stage to the next. Each approval is a row in the table of its version.

The names of the formats, such as `ethotype-document-v1`, count by themselves. A format that a reader of the old one cannot read gets a new name.

[CONFORMANCE.md](CONFORMANCE.md) says what an implementation of a version has to do.

## 0.4, a Draft Specification

| Date | Change | Commit |
| --- | --- | --- |
| 2026-12-30 | The text about the fork of a row in `places` says what the definition says: a node that reports no fork ID does not stand in the way. | this one |
| 2026-12-30 | The text says that a question can name more than one piece of code. The formats had that before. | `1ad685d` |
| 2026-12-30 | How a reader gets from an address to code depends on the kind of chain, and an answer about an address is about the code that was read for it. The limit of 24,576 bytes for code holds for every kind of machine. The text says code and program where it said contract. | `d696de9` |
| 2026-12-30 | **Approved as a Draft Specification** by the maintainer, who is the only participant. | the one that adds this row |
| 2026-12-30 | The text is under the Community Specification License 1.0 and the code under the MIT License, with a scope, notices, how the working group decides, and what an implementation has to do. | `fa99be8`, `d99b27d`, `61572e9` |
| 2026-12-30 | No document gives the name `code-alone` to a model. | `b79129c` |
| 2026-12-29 | A name in the text of a model or a library has no control character and no line separator. | `4813634` |
| 2026-12-29 | Only the model reads code: a rule on a model with parts that uses a name of Lean for bytes is no rule on that model. | `2228e86`, `3c226b9`, `8648dc5`, `4813634` |
| 2026-12-29 | A reader counts each row by itself where the rows together are refused. | `16da6a9` |
| 2026-12-29 | A publisher can say in `models` what a model is called and what it leaves out. | `fafe186` |
| 2026-12-28 | What one try is. A place counts also for a rule without a model. | `d3889bb` |
| 2026-12-28 | How the participants work together, the reader and what is promised. | `4b81f5e`, `f7fc4a3` |
| 2026-12-28 | The formats, defined in Lean. | `b089938` |
