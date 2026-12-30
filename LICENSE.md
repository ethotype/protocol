# Licenses

The specification and the source code of this repository are each under one of two licenses. No file of them is under both. The texts of the licenses and of the policies are copies with terms of their own, which each of them states.

## Specification License

The specification in this repository is subject to the **Community Specification License 1.0**. Its text is in [Community-Specification-License-1.0.md](Community-Specification-License-1.0.md), an unchanged copy from [https://github.com/CommunitySpecification/1.0](https://github.com/CommunitySpecification/1.0) (commit `8a05e46d768ac0525af882b619c42f3380a9e869`).

The specification is these files and no others:

- [PROTOCOL.md](PROTOCOL.md), [README.md](README.md), [CONFORMANCE.md](CONFORMANCE.md) and [CHANGES.md](CHANGES.md),
- the diagrams in [diagrams](diagrams).

[Scope.md](Scope.md) says what the specification covers. [GOVERNANCE.md](GOVERNANCE.md) says how the working group decides, and [Notices.md](Notices.md) has its notices. Whoever contributes agrees to the [Community Specification Contributor License Agreement](Contributor-License-Agreement.md).

## Source Code License

The source code in this repository is subject solely to the MIT License in [LICENSE-MIT](LICENSE-MIT). The source code is:

- every file in Lean: [Ethotype.lean](Ethotype.lean), [Main.lean](Main.lean) and the files in [Ethotype](Ethotype),
- the build files `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`,
- everything in [tests](tests): the scripts and the test cases.

Code that is quoted in the specification is subject to the MIT License too.

In the case of any conflict or confusion within this specification repository between the Community Specification License and the designated source code license, the terms of the Community Specification License shall apply.

Versions of this repository up to commit `b79129c` were published under the MIT License alone and stay available under it.

## What the Specification License grants

This is a summary. The license itself counts.

- **Copyright.** Everyone may copy, change and pass on the specification (section 1.1).
- **Patents.** Each contributor licenses the patent claims that an implementation needs, at no charge, to every licensee (section 2.1). A licensee is whoever has accepted the license in one of the ways of its section 2.1.3: with the license in the root folder of the source code, with the license in what comes with the program, or with an entry in [Notices.md](Notices.md). A licensee gives the same license to the other licensees for its own implementation (section 2.1.2).
- **An implementation** has all required portions of the specification (section 9.8). [CONFORMANCE.md](CONFORMANCE.md) says which they are for each role.
- **Not covered:** claims that were excluded in [Notices.md](Notices.md) (section 3), and patents of third parties who have made no grant under the license, neither as contributors nor as licensees. The license is no assurance that an implementation infringes no rights of others (section 2.1.5).

## Passing the specification on

Whoever passes on the specification or a work made from it, other than an implementation,

- names the working group, the material, its version and where it came from (section 1.2), for example: "Ethotype protocol, version 0.4, https://github.com/ethotype/protocol",
- includes this notice (section 8.2):

> THESE MATERIALS ARE PROVIDED "AS IS." The Contributors and Licensees expressly disclaim any warranties (express, implied, or otherwise), including implied warranties of merchantability, non-infringement, fitness for a particular purpose, or title, related to the materials. The entire risk as to implementing or otherwise using the materials is assumed by the implementer and user. IN NO EVENT WILL THE CONTRIBUTORS OR LICENSEES BE LIABLE TO ANY OTHER PARTY FOR LOST PROFITS OR ANY FORM OF INDIRECT, SPECIAL, INCIDENTAL, OR CONSEQUENTIAL DAMAGES OF ANY CHARACTER FROM ANY CAUSES OF ACTION OF ANY KIND WITH RESPECT TO THIS DELIVERABLE OR ITS GOVERNING AGREEMENT, WHETHER BASED ON BREACH OF CONTRACT, TORT (INCLUDING NEGLIGENCE), OR OTHERWISE, AND WHETHER OR NOT THE OTHER MEMBER HAS BEEN ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
