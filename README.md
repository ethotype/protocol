# The Ethotype protocol

A platform says what it expects of a contract. A developer proves it. You check the proof yourself, whoever delivers it.

![The platform publishes a rule and names its document in ENS or DNS. The developer publishes a proof or sends it to an indexer. The reader finds both, fetches the blocks, takes the code from the chain and lets Lean check the proof.](diagrams/protocol.svg)

- **[How the participants work together](PROTOCOL.md)**: publish, find, fetch, check and stay current, and what an indexer answers.
- **The formats**, on this page: what rules, proofs, models and documents look like.

**Version 0.4, a Draft Specification.** [CHANGES.md](CHANGES.md) lists every change and says what the stages mean, and [CONFORMANCE.md](CONFORMANCE.md) what an implementation has to do. The text is under the Community Specification License 1.0 and the code under the MIT License: [LICENSE.md](LICENSE.md) says what that grants. [Scope.md](Scope.md) says what the specification covers.

The formats and the reader are defined by a program in [Lean](https://lean-lang.org). Give it any bytes, and it says whether they are in order. Give it a question with its proofs, and it says PASS, FAIL or UNKNOWN. It also proves what the protocol promises: [no source, no gateway and no indexer can cause a PASS without a proof](PROTOCOL.md#what-is-promised).

```sh
lake build
lake env python3 tests/run.py
```

```
253 documents, 88 questions, 13 names, 24 seals, 1232 closed names, 0 different
```

## How the formats fit together

![A domain names one document. The document lists rules and proofs. A proof is about one rule and one contract. A rule is written with a model, and a proof can use a library that rests on the same model.](diagrams/overview.svg)

## The document

![The lists of a document: rules, proofs, replaced, places, models, older, indexers and blocks, each with the question that it answers.](diagrams/document.svg)

A document has no results. It says where a proof is, and what the proof shows comes out when somebody checks it.

## A rule

This rule says that a contract has three bytes. Each row makes one term out of the rows before it, and the last row is the rule:

![The table of the rule, and the same rule as a tree of terms.](diagrams/rule.svg)

The rows are `c` a name of Lean, `a` a function applied to something, `b` a variable, `n` a number and `l` a function. [Table.lean](Ethotype/Table.lean) has all of them.

## A proof

A proof has the same rows. This one proves the rule for the contract `60f400`:

```
ethotype-proof-v1 PASS RULE 3 480c18dd5a91639a76603eca4864f973e25e2aa031568d9bc4c1818addc95af9 - -
c Eq.refl 1
c Nat
a 0 1
n 3
a 2 3
```

The first line has the CID of the rule, and the size and the SHA-256 of the contract. The last row says `Eq.refl 3`: three is three.

## A check

![The reader writes the sentence to prove from the rule and the contract, and the kernel of Lean compares the proof with it. The answer is PASS, FAIL or UNKNOWN.](diagrams/check.svg)

## What changes when

| What happens | What is new | What stays |
| --- | --- | --- |
| Somebody proves your rule for their contract | Their proof | Everything of yours, your record too |
| You publish one more rule | The rule and your document | All other rules and their proofs |
| You correct a rule | The rule, its proofs and your document, where `replaced` leads from the old rule to the new one | The model and all other rules |
| A fork that your model covers | One row in `places` | All rules and proofs |
| A fork that changes what your model says | A model, with its rules and proofs, and a row in `places` | The old ones, for the time before the fork |

## The definition

| What | Name of its format | Defined in |
| --- | --- | --- |
| The document of a publisher | `ethotype-document-v1` | [Document.lean](Ethotype/Document.lean) |
| A page of older proofs | `ethotype-page-v1` | [Document.lean](Ethotype/Document.lean) |
| A rule | `ethotype-rule-v1` | [Rule.lean](Ethotype/Rule.lean), [Table.lean](Ethotype/Table.lean) |
| A model or a library | `ethotype-ndjson-zlib-v1` | [Model.lean](Ethotype/Model.lean), [Text.lean](Ethotype/Text.lean) |
| A proof | `ethotype-proof-v1` | [Proof.lean](Ethotype/Proof.lean) |
| Names for the parts of a rule | `ethotype-names-v1` | [Labels.lean](Ethotype/Labels.lean) |

Four files say what it all means:

- [Statement.lean](Ethotype/Statement.lean): the sentence that a proof has to prove.
- [Check.lean](Ethotype/Check.lean): from a question and its proofs to an answer.
- [Standing.lean](Ethotype/Standing.lean): what a verdict is worth after a rule was replaced or a chain had a fork.
- [Reader.lean](Ethotype/Reader.lean): what a reader says after all that was delivered, and the promises.

[Facts.lean](Ethotype/Facts.lean) has what is proved about the format itself. For example, a key that a reader does not know never changes whether a document is in order, so a later version can add keys.

## Write your own reader

The files in [tests](tests) are for every language. [documents.json](tests/documents.json) has documents with the answer to each. [questions.json](tests/questions.json) has rules, proofs and models with what they show. [seals.json](tests/seals.json) has rules with the names through which they handle code, [bytes.txt](tests/bytes.txt) has every name of Lean that a rule on a model with parts cannot use, and [aliases.txt](tests/aliases.txt) what Lean has of bytes under another name.

To compare more, send your own blocks to both programs. This is the smallest document, `{"format": "ethotype-document-v1"}`:

```sh
printf 'document\ta166666f726d6174746574686f747970652d646f63756d656e742d7631' | lake exe ethotype-format
```

```
yes
```

If you run an indexer, [tests/indexer.py](tests/indexer.py) asks it for everything that the protocol wants.
