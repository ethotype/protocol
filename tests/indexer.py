"""Asks an indexer for everything that the protocol wants from it: lake build && python3 tests/indexer.py https://ethoindex.winterlock.app"""
import base64, hashlib, json, pathlib, subprocess, sys, time, urllib.error, urllib.request

address = sys.argv[1].rstrip("/")
program = pathlib.Path(__file__).parent.parent / ".lake/build/bin/ethotype-format"
bad = []


class Stay(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *_):
        return None


def ask(path, data=None, **headers):
    request = urllib.request.Request(address + path, data=data, headers={"User-Agent": "ethotype-indexer-test", **headers})
    try:
        answer = urllib.request.build_opener(Stay).open(request, timeout=20)
    except urllib.error.HTTPError as error:
        answer = error
    return answer.status, answer.headers, answer.read(1048577)


def cid(codec, block):
    return "b" + base64.b32encode(bytes([1, codec, 0x12, 0x20]) + hashlib.sha256(block).digest()).decode().lower().rstrip("=")


def links(block):
    for part in block.split(b"\xd8\x2a\x58\x25\x00")[1:]:
        yield "b" + base64.b32encode(part[:36]).decode().lower().rstrip("=")


def good(kind, block):
    line = f"{kind}\t{block.hex()}\n"
    return subprocess.run([program], input=line, capture_output=True, text=True).stdout == "yes\n"


def want(what, true):
    if not true:
        bad.append(what)


status, headers, document = ask("/document")
want("GET /document has the document", status == 200 and good("document", document))
want("its type is application/vnd.ipld.dag-cbor", headers["Content-Type"] == "application/vnd.ipld.dag-cbor")
want("its ETag is the CID in quotation marks", headers["ETag"] == f'"{cid(0x71, document)}"')
want("a page in a browser can read it", headers["Access-Control-Allow-Origin"] == "*")
if headers["ETag"]:
    want("the same If-None-Match gives 304", ask("/document", **{"If-None-Match": headers["ETag"]})[0] == 304)

# Every block that the document or one of its pages links
seen, due = set(), list(links(document))
while due:
    link = due.pop()
    if link in seen:
        continue
    seen.add(link)
    time.sleep(0.03)
    status, headers, block = ask("/ipfs/" + link)
    if status != 200 or cid(0x71 if link.startswith("bafy") else 0x55, block) != link:
        bad.append(f"GET /ipfs/{link} has this block")
    elif good("page", block):
        due += links(block)
want("a page in a browser can read a block", not seen or headers["Access-Control-Allow-Origin"] == "*")
want("a CID that it does not have gives 404", ask("/ipfs/" + cid(0x55, b"nobody has this block"))[0] == 404)

status, _, answer = ask("/document", data=b"no document")
want("POST /document says why it takes something not", 400 <= status < 500 and isinstance(json.loads(answer).get("error"), str))

for what in bad:
    print("not so:", what)
print(f"{len(seen)} blocks, {len(bad)} wrong")
sys.exit(bool(bad))
