# How the participants work together

The formats say what a rule, a proof and a document are. This page says who does what with them.

Version 0.4, a Draft Specification. See [CHANGES.md](CHANGES.md).

![The platform publishes a rule and names its document in ENS or DNS. The developer publishes a proof or sends it to an indexer. The reader finds both, fetches the blocks, takes the code from the chain and lets Lean check the proof.](diagrams/protocol.svg)

| Who | Does what | Needs |
| --- | --- | --- |
| **Platform** | Publishes rules, and says when one is out of date or wrong | A name in ENS or DNS, a node of IPFS |
| **Developer** | Proves a rule for a program. Anybody else can do that too. | Nothing. With a name the proof is listed under it. |
| **Indexer** | Lists the proofs of everybody and hands out their blocks | A web address |
| **Reader** | Asks a question and checks the proof itself, in a wallet or a tool | Lean |

One program can be all of them. No participant needs the permission of another one.

## 1. Publish

**Blocks.** Rules, models, libraries, proofs and documents are blocks of at most 1 MiB on IPFS. The CID of a block is its name, so it never changes.

**One document.** Everything that a publisher says is in one [document](Ethotype/Document.lean). Its CID is in one record of the name:

| Name | Record | Value |
| --- | --- | --- |
| `example.eth` | ENS text record `eth.ethotype` | `ipfs://DOCUMENT` |
| `example.org` | DNS TXT record `_dnslink.etho.example.org`, in a zone with DNSSEC | `dnslink=/ipfs/DOCUMENT` |

The value is exactly this: no path, no IPNS name, no gateway, and one record only.

**The next document** starts from the one that the name has now:

- It keeps all keys that the publisher's program does not know.
- It keeps the rows in `replaced`, unless the publisher takes one back. Without them, a verdict that no longer counts would count again.
- If a name leads to another rule than before and the old rule has no other name, `replaced` gets a row from the old one to the new one.
- If the present document cannot be read, the program stops. Only the publisher can decide to begin anew.

**Without a name.** A developer sends an indexer a document that has the proofs in `blocks`. See [below](#what-an-indexer-answers).

## 2. Find

A question starts with a rule, named by its CID or as `example.eth/rule-name`, and with code: the bytes of a program, or an address where they are.

**From a name to its document.** An answer from DNS counts only with a valid DNSSEC signature. A record in ENS counts if the reader's own Ethereum node says so, or if two services that are independent of each other say the same. An error is no answer: it does not mean that the name has no document.

**From a question to its proofs.** Each document lists proofs with the CID of the rule and the SHA-256 of the code. Anybody's list will do. The usual order is

1. the document that the rule comes from, with the pages in `older`,
2. other documents that the reader knows,
3. the indexers.

A reader loads whole lists and searches them itself, so a list tells nobody what it asks about. Whoever delivers the block of a proof sees which one it is, unless the proof came with the document.

**Junk does not end the search.** A reader goes on after a proof that Lean does not accept, and after one that says nothing about these values. It may stop after a number of tries, at least four. It counts them for each source alone, so nobody can use up the tries of somebody else. A proof together with those that show its premises is one try, and a reader first takes the ones of the same source. In a document its own rows come first, then its pages in the order of `older`.

**From the chain to new publishers.** A resolver of ENS logs each change of a text record. The hash of the key `eth.ethotype` is `0x87ef8a99d159d868c9cba060bec7dde91443534383c6b69a5dbc5344f257f57d`, so one query finds all candidates. Such an entry is only a hint. The record that the name has now is what counts.

## 3. Fetch

A block can come from anywhere: from IPFS, a gateway, an indexer, a folder, or from `blocks` in a document. **The reader computes the CID of what it gets.** If it is another one, it has got nothing and asks somebody else.

## 4. Check

The reader settles the question before it reads anything that a stranger has written for the proof: the rule from its CID, the model from the rule, the code from [its address](#from-an-address-to-code) or from a file. From these it writes the [sentence to prove](Ethotype/Statement.lean) itself. Then the kernel of Lean [compares the proof with it](Ethotype/Check.lean).

| Answer | Meaning |
| --- | --- |
| PASS | It is proved that the rule holds for this code |
| FAIL | It is proved that it does not |
| UNKNOWN | Everything else |

**Only the model reads code.** A model with parts describes a machine. A rule on it compares code and hands it to names of its model. If it uses a name that Lean itself has for bytes, such as `ByteArray.size`, it is no rule on that model, and the answer is UNKNOWN. These are the names with `ByteArray` anywhere in their type. So a rule cannot take the code apart beside its model. The types that a rule brings are read like its term, and a field out of a structure counts as the constructor of that structure. A rule on a model without parts has no machine behind it and reads the bytes itself. This is `Rule.isSealed` in [Check.lean](Ethotype/Check.lean).

The names of the model are not asked, and one of them can hand out single bytes. So whoever shows a rule shows the names of its model through which it handles code. They are `Rule.hands` in the same file.

## 5. Stay current

A proof stays true for ever. What changes is whether it still answers what the user wants to know. Before a verdict counts, the reader looks at [two lists](Ethotype/Standing.lean) in two documents: that of the name that the rule came from, and that of `ethotype.eth`. A rule that was named by its CID alone has only the second one. A user can choose other names in their place.

| About | Whose word counts |
| --- | --- |
| A rule | The name that it came from |
| A model | That name for its own rules, and `ethotype.eth` for all |
| A version of Lean or of a checker | `ethotype.eth` |
| Which model describes a chain now | Both. Each one that knows the model has to agree, and at least one has to know it. |

- `replaced` with the kind `outdated`: the verdict counts, and the user hears of the new one. With any other kind, also with one that the reader does not know, the answer is UNKNOWN.
- `places`: the row of the latest fork that has begun has to name the model of the rule. A fork that nobody has described yet gives UNKNOWN. A row can name its fork by an ID. If a node reports the ID of its fork, it has to be the one of the row. If the node reports none, or the row has none, the time of the row counts. For `eip155` the ID is the one that a node gives with `eth_config`. This is about code at an address. A rule about nothing but the bytes needs no place, but if a list has one for its model, that counts.
- A reader asks for each list again after a day at the latest. If it cannot be read, the last one that the reader has seen keeps counting, and the reader says so if that one is old. If it has never seen one, it says that a notice can go unseen.

No list of an indexer counts here.

## 6. Say what a model is

A model has no name of its own, only its CID. A publisher can describe it in `models` of its [document](Ethotype/Document.lean): a `name`, in `summary` what the model describes, in `gaps` what it leaves out, and more in `details`.

**Each publisher speaks for itself.** Anybody can describe any model, also one of somebody else. No name is the right one, and nobody keeps a register of them.

| Who shows | Shows what |
| --- | --- |
| A reader with a rule | The words of the document that the rule came from |
| Whoever shows a model by itself, such as an explorer | One entry for the CID, with every name and whose it is |

- **Gaps add up.** Each gap that any document states is shown, with the name of who said it. A `summary` is the word of one publisher and is shown as that.
- **Whoever shows them chooses whom to listen to**, because anybody can write a false warning about the model of others.
- **A description never changes a verdict.** What counts for a verdict is in [section 5](#5-stay-current).
- **A model without parts** describes no machine: a rule on it has nothing but the code and reads its bytes itself. Every reader calls it `code-alone`. No document uses that name in `models`, so nobody can give it to a model with a machine. A document can describe the model without parts in its own words.

## From an address to code

A proof is about bytes: it names their number and their SHA-256. Code has up to 24,576 bytes on every kind of machine: what is to be proved has to be small. Whoever asks about an address first gets the bytes that are there. What that means depends on the kind of chain, which is the first part of its name in CAIP-2, the common way to name chains, such as `eip155` in `eip155:1` for Ethereum:

| Kind of chain | The code at an address | What else a rule can ask for |
| --- | --- | --- |
| `eip155` | The code of the account, as a node gives it with `eth_getCode` | The inputs of [Rule.lean](Ethotype/Rule.lean): with `code:` a further contract, whose address is in a storage slot of the first, and `storage:`, `address` and `chainid` |

Another kind of chain has no row yet. There a reader asks about bytes, and a rule has no inputs but `wallet:`.

**More than one piece.** A rule can ask for further pieces of code, such as a contract that the first one calls. Then the question names every piece by its bytes, and the first piece is the one that the question is about. The same first piece with another second one is another question, and can have another answer. How a reader finds the further pieces depends on the kind of chain as well.

**Code can change.** An answer about an address is about the bytes that the reader found there for this answer. The next answer begins with reading them again. A reader that shows an earlier answer says from when it is.

## What an indexer answers

| Request | Answer |
| --- | --- |
| `GET /document` | Its own document, as `application/vnd.ipld.dag-cbor`, with the CID in quotation marks as `ETag`. With the same `If-None-Match` the answer is 304. |
| `GET /ipfs/CID` | Each block that the document or one of its pages links, as `application/vnd.ipld.raw` |
| `POST /document` | Takes a document with `proofs` and, in `blocks`, the proofs themselves. `?name=example.org`, up to 8 times, says who has published the rules. The answer is `{"document": CID, "proofs": [CID]}` with the proofs that it lists now, or `{"error": TEXT}`. |

No answer is larger than 1 MiB, none is a redirect, and those to `GET` have the header `Access-Control-Allow-Origin: *`.

This asks an indexer for all of that:

```sh
lake build
python3 tests/indexer.py https://ethoindex.winterlock.app
```

An indexer decides what it lists and checks. What it has checked, it can say in a block of its own that `checks` in its document links. That is a note for people and for other indexers. A reader checks for itself.

## `ethotype.eth`

One name has a task that no other one has. Its document says

- which `indexers` a reader asks if the user has chosen none,
- which model describes which chain from when on, in `places`,
- which model, which version of Lean and which checker is wrong, in `replaced`.

It publishes no rules. Whoever holds the name can hold back verdicts for all who have not chosen other names, and can take that back. With a wrong row in `places` they can let a verdict count for a fork that its model does not describe. They cannot make a verdict: that takes a proof that Lean accepts.

## What is promised

These sentences are [proved in Lean](Ethotype/Reader.lean) for every reader that answers as described here, whatever is delivered and by whom:

| Promise | Theorem |
| --- | --- |
| Without a proof that Lean accepts for this rule and this code, there is no PASS and no FAIL. | `no_verdict_without_a_proof` |
| A PASS or FAIL about a rule on a model with parts means that no rule behind it uses a name that Lean itself has for bytes. | `only_the_model_reads_code` |
| The same proofs never give two different verdicts, wherever their blocks come from. | `who_delivers_makes_no_difference` |
| If a good proof is among the first tries that a reader takes from one source, no other source can prevent the verdict. | `one_good_source_is_enough` |
| Lists can hold a verdict back and never turn it into another one. | `a_list_never_turns_a_verdict` |
| If nobody answers, the answer is UNKNOWN. | `silence_is_unknown` |

They rest on the kernel of Lean, on SHA-256, so that nobody has two blocks with one CID, and on the service that says which code is at an address.
