# Versions and changes

## Stages

- **Draft Specification.** It can change. Each change is listed here with its date.
- **Approved Specification.** It does not change. A correction is a new version with a new number.

The names of the formats, such as `ethotype-document-v1`, count by themselves. A format that a reader of the old one cannot read gets a new name.

A reader conforms to a version if it gives the answers that the files in [tests](tests) have for that version.

## 0.4, a Draft Specification

| Date | Change | Commit |
| --- | --- | --- |
| 2026-12-30 | The specification is under the Community Specification License 1.0, with a scope and notices. | this one |
| 2026-12-30 | No document gives the name `code-alone` to a model. | `b79129c` |
| 2026-12-29 | A name in the text of a model or a library has no control character and no line separator. | `4813634` |
| 2026-12-29 | Only the model reads code: a rule on a model with parts that uses a name of Lean for bytes is no rule on that model. | `2228e86`, `3c226b9`, `8648dc5`, `4813634` |
| 2026-12-29 | A reader counts each row by itself where the rows together are refused. | `16da6a9` |
| 2026-12-29 | A publisher can say in `models` what a model is called and what it leaves out. | `fafe186` |
| 2026-12-28 | What one try is. A place counts also for a rule without a model. | `d3889bb` |
| 2026-12-28 | How the participants work together, the reader and what is promised. | `4b81f5e`, `f7fc4a3` |
| 2026-12-28 | The formats, defined in Lean. | `b089938` |
