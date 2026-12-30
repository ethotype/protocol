# How the working group decides

The working group of this repository works by three policies of the Community Specification process. The copies in [policies](policies) are unchanged, from [https://github.com/CommunitySpecification/1.0](https://github.com/CommunitySpecification/1.0) at commit `8a05e46d768ac0525af882b619c42f3380a9e869`:

- [Governance Policy 1.0](policies/Governance-Policy-1.0.md)
- [Contribution Policy 1.0](policies/Contribution-Policy-1.0.md)
- [Code of Conduct](policies/Code-of-Conduct.md)

These copies are what the [Contributor License Agreement](Contributor-License-Agreement.md) means here. A later version of a policy counts only after the working group has approved it.

This page says how the working group applies them.

## Who

- **Maintainer** and **editor** are named in [Notices.md](Notices.md).
- **Participants** are those who have contributed under the license. Each one is listed in [Notices.md](Notices.md), with whether they take part for themselves or for a company.

## Contributions

- Before a first contribution, a participant adds their own entry to **Participants** in [Notices.md](Notices.md), with a commit or a pull request of their own. Nobody makes that entry for somebody else. For a company, a person who may sign for it makes it.
- The maintainer merges a contribution to the specification only from somebody who has such an entry.
- The entry of whoever brings in material that was written before says so, and with it that they have the right to contribute it.

## Decisions

- A decision is made in an issue or a pull request of this repository.
- The maintainer says what the consensus is, after the views and objections of the participants were considered, and writes down there what was decided and on which grounds. Agreement of all is preferred and not required.
- **Appeal.** Anybody can appeal with an issue or a pull request whose title begins with `Appeal:`. The maintainer answers in writing within 30 days.

## Stages

| Stage | Meaning | How it is reached |
| --- | --- | --- |
| Pre-Draft | A text that somebody has proposed | The maintainer takes it into the repository |
| Draft Specification | The basis of all further work. It can change. | Approval of the working group |
| Approved Specification | The working group has reached what [Scope.md](Scope.md) describes. It does not change. | Approval of the working group, announced in an issue at least 45 days before |

Each approval is a row in [CHANGES.md](CHANGES.md) with its date, its commit and the issue or pull request that has the consensus. Without that row, a version stays at its stage. The first approval, of 0.4 as a Draft Specification, was made by the maintainer as the only participant, and its commit is the record.

These are the stages of the governance policy. They defer nothing in the license: it calls every version that is not an Approved Specification a Draft Specification (section 9.6), so its commitments hold for a Pre-Draft too.

## Patent exclusions

Section 3 of the license says when a contributor can exclude patent claims, with an entry in **Exclusions** of [Notices.md](Notices.md). This is a summary, and the license itself counts:

- **After a contribution** (section 3.1): within 45 days of the date of that contribution. No notice is possible for material that was in a draft for more than 45 days before that contribution.
- **Before a Draft Specification becomes an Approved Specification** (section 3.2): only for claims that could not have been excluded under section 3.1. It is no second chance for those.

The repository records the date of each merge and of each announcement. That is a record for the working group. It does not decide how a period of the license runs.

## Withdrawal

A participant withdraws with an entry in **Withdrawals** of [Notices.md](Notices.md). What they have committed to until that day stays in effect (section 2.3).

## Other standards bodies

No Draft Specification and no Approved Specification goes to another standards organization without the approval of the working group, recorded like every other decision. The maintainer coordinates the submission.
