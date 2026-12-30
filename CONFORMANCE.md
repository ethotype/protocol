# What an implementation has to do

An implementation takes one or more of three roles: publisher, indexer, reader. A platform and a developer are both publishers. The required portions of the specification for an implementation are what all roles share and what its own roles have below. A program with one role is an implementation.

The definition in Lean in this repository says exactly which bytes are in order and which answer follows from them. An implementation gives the same answers as the definition at the commit of its version. [CHANGES.md](CHANGES.md) has the commits.

## All roles

| Required | Described in | Defined in | Tested by |
| --- | --- | --- | --- |
| A block has 1 to 1,048,576 bytes, and code has up to 24,576. Its name is its CID: version 1, SHA-256, codec raw or DAG-CBOR, written in base32 with the prefix `b`. | [Publish](PROTOCOL.md#1-publish) | [Blocks.lean](Ethotype/Blocks.lean) | [questions.json](tests/questions.json) |
| Whoever gets a block computes its CID and takes the block only if that is the CID asked for. | [Fetch](PROTOCOL.md#3-fetch) | [Reader.lean](Ethotype/Reader.lean) | |
| A document or a page is in order exactly if the definition says so. A key that the program does not know changes nothing. | [The document](README.md#the-document) | [Document.lean](Ethotype/Document.lean), [Facts.lean](Ethotype/Facts.lean) | [documents.json](tests/documents.json) |

## Publisher

| Required | Described in | Defined in | Tested by |
| --- | --- | --- | --- |
| Every block that it publishes is in order: document, page, rule, model, library, proof. | [The formats](README.md#the-definition) | The file of each format | [documents.json](tests/documents.json), [questions.json](tests/questions.json) |
| The name has one record with exactly the value of the table. | [Publish](PROTOCOL.md#1-publish) | | |
| The next document starts from the present one: it keeps unknown keys and the rows in `replaced`, adds a row when a name leads to another rule, and stops if the present document cannot be read. | [Publish](PROTOCOL.md#1-publish) | | |
| Without a name: the document that goes to an indexer has the proofs in `blocks`. | [Publish](PROTOCOL.md#1-publish), [What an indexer answers](PROTOCOL.md#what-an-indexer-answers) | [Document.lean](Ethotype/Document.lean) | [documents.json](tests/documents.json) |
| No row in `models` has the name `code-alone`. | [Say what a model is](PROTOCOL.md#6-say-what-a-model-is) | [Document.lean](Ethotype/Document.lean) | [documents.json](tests/documents.json) |

Optional: names for the parts of a rule ([Labels.lean](Ethotype/Labels.lean)), and the lists `models`, `older`, `indexers` and `places`. Whoever writes one of them writes it as defined.

## Indexer

| Required | Described in | Defined in | Tested by |
| --- | --- | --- | --- |
| It answers `GET /document`, `GET /ipfs/CID` and `POST /document` as the table says, with the limits below the table. | [What an indexer answers](PROTOCOL.md#what-an-indexer-answers) | | [indexer.py](tests/indexer.py) |
| Its own document and every page of it are in order. | [The document](README.md#the-document) | [Document.lean](Ethotype/Document.lean) | [indexer.py](tests/indexer.py) |
| It hands out each block that its document or one of its pages links. | [What an indexer answers](PROTOCOL.md#what-an-indexer-answers) | | [indexer.py](tests/indexer.py) |

Optional: which proofs it lists, whether it checks them, and the block that `checks` links.

## Reader

| Required | Described in | Defined in | Tested by |
| --- | --- | --- | --- |
| From a name to its document: DNS only with a valid DNSSEC signature, ENS from the reader's own node or from two independent services. An error is no answer. | [Find](PROTOCOL.md#2-find) | | |
| It loads whole lists and searches them itself. It goes on after a proof that does not count, and takes at least four tries from each source, counted for each source alone. | [Find](PROTOCOL.md#2-find) | [Reader.lean](Ethotype/Reader.lean) | |
| Asked about an address, it reads the code there for each answer, as the row of the kind of chain says. | [From an address to code](PROTOCOL.md#from-an-address-to-code) | | |
| It settles rule, model and code first and writes the sentence to prove itself. | [Check](PROTOCOL.md#4-check) | [Statement.lean](Ethotype/Statement.lean) | [questions.json](tests/questions.json) |
| PASS or FAIL only with a proof of that sentence that the kernel of Lean accepts. Everything else is UNKNOWN. | [Check](PROTOCOL.md#4-check) | [Check.lean](Ethotype/Check.lean), [Reader.lean](Ethotype/Reader.lean) | [questions.json](tests/questions.json) |
| A rule on a model with parts that uses a name of Lean for bytes is no rule on that model. | [Check](PROTOCOL.md#4-check) | [Rule.lean](Ethotype/Rule.lean), [Model.lean](Ethotype/Model.lean) | [seals.json](tests/seals.json), [bytes.txt](tests/bytes.txt), [aliases.txt](tests/aliases.txt) |
| Before a verdict counts, it looks at `replaced` and `places` in the document of the name that the rule came from and in that of `ethotype.eth`, or in those that the user chose instead. It asks for them again after a day at the latest. | [Stay current](PROTOCOL.md#5-stay-current) | [Standing.lean](Ethotype/Standing.lean), [Reader.lean](Ethotype/Reader.lean) | |
| No list of an indexer changes a verdict. | [Stay current](PROTOCOL.md#5-stay-current) | [Reader.lean](Ethotype/Reader.lean) | |

Optional: to show what a model is, to show names for the parts of a rule, and to find new publishers from the chain. A reader that shows a model does it as in [Say what a model is](PROTOCOL.md#6-say-what-a-model-is): the model without parts is `code-alone`, every gap is shown with who said it, and a description never changes a verdict.

## The tests

```sh
lake build
lake env python3 tests/run.py
python3 tests/indexer.py https://ADDRESS-OF-THE-INDEXER
```

The first asks the definition about every test file. An implementation in another language reads the same files and gives the same answers. The second asks an indexer.

A row without a test is required all the same.
