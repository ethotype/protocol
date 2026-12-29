"""Asks the definition about every test file: lake build && lake env python3 tests/run.py"""
import base64, json, pathlib, subprocess, sys, tempfile, zlib

here = pathlib.Path(__file__).parent
program = here.parent / ".lake/build/bin/ethotype-format"
bad = []


def ask(lines, *args):
    done = subprocess.run([program, *args], input="".join(line + "\n" for line in lines), capture_output=True, text=True)
    answers = done.stdout.splitlines()
    if done.returncode or len(answers) != len(lines):
        sys.exit(done.stderr or "The program did not answer every question")
    return answers


def compare(what, name, expected, answer):
    if expected != answer:
        bad.append(f"{what} {name}: expected {expected}, and the definition says {answer}")


# Documents: is this in order?
documents = json.loads((here / "documents.json").read_text())
for d, answer in zip(documents, ask([("page" if d.get("page") else "document") + "\t" + d["hex"] for d in documents])):
    compare("document", d["what"], "yes" if d["ok"] else "no", answer)

# Rules, models, libraries and proofs: what is the answer to this question?
tests = json.loads((here / "questions.json").read_text())
blocks = {cid: base64.b64decode(block) for cid, block in tests["blocks"].items()}
with tempfile.TemporaryDirectory() as folder:
    for cid, block in blocks.items():
        (pathlib.Path(folder) / cid).write_bytes(block)
        try:
            stream = zlib.decompressobj()
            text = stream.decompress(block)
            if stream.eof and not stream.unused_data and text:
                (pathlib.Path(folder) / (cid + ".unpacked")).write_bytes(text)
        except zlib.error:
            pass
    questions = tests["questions"]
    lines = [json.dumps({**q, "values": [[str(v) for v in row] for row in q["values"]]}) for q in questions]
    for q, line in zip(questions, ask(lines, "check", folder)):
        compare("question", q["name"], " ".join(q["answers"]) if q["answers"] else "refused", line.split("\t")[1])

# Names: do they fit the rule? Some need the model as well, because it has names of its own.
names = [n for n in tests["names"] if not n.get("needs the model")]
table = lambda rule: next(b for b in links(blocks[rule]) if b.startswith("bafkrei"))


def links(block):
    alphabet = "abcdefghijklmnopqrstuvwxyz234567"
    for part in block.split(b"\xd8\x2a\x58\x25\x00")[1:]:
        number = int.from_bytes(part[:36], "big") << 2
        yield "b" + "".join(alphabet[number >> 5 * i & 31] for i in reversed(range(58)))


for n, answer in zip(names, ask([f"names\t{blocks[n['names']].hex()}\t{blocks[table(n['rule'])].hex()}" for n in names])):
    compare("names", n["name"], "yes" if n["good"] else "no", answer)

# The sealed box: which names of Lean for bytes does a rule use, and through which names of its model does it handle code?
seals = json.loads((here / "seals.json").read_text())
with tempfile.TemporaryDirectory() as folder:
    for cid, block in seals["blocks"].items():
        block = base64.b64decode(block)
        (pathlib.Path(folder) / cid).write_bytes(block)
        try:
            (pathlib.Path(folder) / (cid + ".unpacked")).write_bytes(zlib.decompress(block))
        except zlib.error:
            pass
    some = lambda all: " ".join(all) or "-"
    for r, answer in zip(seals["rules"], ask([r["rule"] for r in seals["rules"]], "seal", folder)):
        compare("seal", r["what"], "no rule" if r["opens"] is None else some(r["opens"]) + "\t" + some(r["hands"]), answer)

# The names of Init and Std that a rule on a model with parts cannot use, and what Lean has of bytes under another name.
# Both are facts about the version of Lean in Model.lean. If one differs, somebody has to look at the sealed box again.
for mode in ["bytes", "aliases"]:
    pinned = (here / (mode + ".txt")).read_text().splitlines()
    done = subprocess.run([program, mode], capture_output=True, text=True)
    if done.returncode or done.stdout.splitlines() != pinned:
        bad.append(f"{mode}: the definition says {len(done.stdout.splitlines())} lines, and the file has {len(pinned)}")
closed = (here / "bytes.txt").read_text().splitlines()

print(f"{len(documents)} documents, {len(questions)} questions, {len(names)} names, {len(seals['rules'])} seals, {len(closed)} closed names, {len(bad)} different")
print(*bad, sep="\n", end="")
sys.exit(bool(bad))
