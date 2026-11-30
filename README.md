# Cyclic shifts of group sequencings

**Iulian Robert Andrei**, with **OpenAI Codex** assisting with the proof and Lean formalization.

Independent researcher, Bucharest, Romania · [andreiiulianrobert@gmail.com](mailto:andreiiulianrobert@gmail.com) · [GitHub profile](https://github.com/IulianRobert94)

Zack Baker asked whether a nontrivial rotation of the nonzero entries of a constructive ordering of the residues modulo n can still be constructive. An ordering is constructive when its partial sums, starting with zero, are all distinct. The answer is **no**, for every shift. The proof works for every finite abelian group. [Baker’s question 021:10, page 7](https://westcoastnumbertheory.org/wp-content/uploads/2022/12/wcnt-problems-2021.pdf#page=7) · [The Lean proof](Baker.lean)

Let the nonzero entries be divided into two nonempty consecutive lists A and B. Write a,b for their lengths and u,v for their sums. Let H=u+v. The sum of the elements of the group is H, and pairing each element with its additive inverse gives 2H=0. In a constructive ordering, the partial sums visit every group element exactly once. In particular an interior partial sum equals neither 0 nor the endpoint H.

Suppose both AB and BA are constructive. The sum of their partial sums must be the same. In AB, the prefixes inside B contribute b copies of u in addition to their own prefix sums. In BA, the prefixes inside A contribute a copies of v. Cancelling the common contributions gives bu=av. The group has order a+b+1, so (a+b+1)u=0. It follows that u=−aH. Since 2H=0, this puts the interior partial sum u in {0,H}, a contradiction. For the one-element group the only rotation equals the original empty list.

Basil Gordon determined which finite abelian groups admit sequencings. His existence theorem and the fact that their total sum is the unique involution are classical. Here the statement concerns the rotations of one given sequencing. Our check of the conference archive and related literature found no earlier explicit answer to Baker’s numbered question. Historical priority is unconfirmed. [Gordon (1961), Theorem 1](https://msp.org/pjm/1961/11-4/pjm-v11-n4-p14-p.pdf) · [Conference problem sets](https://westcoastnumbertheory.org/problem-sets/)

## Verification

Lean 4.33.1 checks the statement for cyclic groups as Baker.wcnt_021_10 and the general equivalence as Baker.constructive_rotate_iff. The kernel uses only propext, Classical.choice and Quot.sound. From this repository run the following commands.

    lake exe cache get
    lake build

[Software Heritage snapshot of the proof sources](https://archive.softwareheritage.org/swh:1:snp:cdd1294119126fc93b756cf84a7ed9ed98e5a844/) · [Publication and priority record](PRIORITY.md) · [Lean build history](https://github.com/IulianRobert94/baker-group-sequencings/actions/workflows/lean.yml)
