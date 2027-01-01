# Continuous selections and clopen π-bases in regular spaces

For a Hausdorff space X let F(X) be the set of its nonempty closed subsets with the Vietoris topology.
A *continuous selection* for F(X) is a continuous map f : F(X) → X with f(S) ∈ S for every S.

**Theorem.** Let X be a regular Hausdorff space in which every point is the intersection of the clopen
sets that contain it. If F(X) has a continuous selection, then

1. every nonempty open set of X contains a nonempty clopen set (X has a *clopen π-base*), and
2. the values f(X) of the continuous selections f for F(X) are dense in X.

This covers all metrizable spaces of this kind. Instead of regularity it is enough that X is
*quasi-regular*: every nonempty open set contains the closure of a nonempty open set. If "regular" is
dropped from the first sentence of the theorem, then 1, 2 and quasi-regularity are equivalent.

The theorem answers, for regular spaces, a question of V. Gutev and T. Nogura (2004, Problem 4.3; again
in *Open Problems in Topology II*, 2007, Problem 391). Gutev repeats it in a paper of November 2026
(arXiv:2606.01431v3, Question 5) and writes that it "is open even in the special case of (separable)
metrizable spaces". We found no earlier answer for regular or metrizable spaces.

* [PROOF.md](PROOF.md): the complete proof, about two pages.
* [Selections391.lean](Selections391.lean): the same proof in Lean 4 with Mathlib.

## What is proved, assumed and unchecked

| | |
|---|---|
| Proved | The theorem, its version for quasi-regular spaces, and the equivalence. All of it is formalised, without `sorry` and without `native_decide`. |
| Assumed | Only the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`. |
| Checked by program | Lean 4.36.0; Lean's kernel again on the compiled file (`leanchecker-paranoid`); [nanoda](https://github.com/ammkrn/nanoda_lib), an independent kernel written in Rust. |
| Not checked | No mathematician has reviewed the text yet. That we found no earlier answer does not prove that there is none. |

## How to check it

With [elan](https://github.com/leanprover/elan) and git installed:

```
./check/run.sh                  # downloads the compiled Mathlib (about 7 GB), then runs all three checks
python3 check/definitions.py    # compares the definitions with those of Formal Conjectures
```

The checks take about one minute after the download. [check/results.txt](check/results.txt) is the
output of our run. The definitions of a selection, of F(X) and of the set of values are copied unchanged
from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) (`Chapter17.lean`), where
the question is stated as `problem_391` and `problem_391_clopen` for all Hausdorff spaces.

| Statement | Name in Lean |
|---|---|
| Clopen π-base and dense values, quasi-regular X | `clopen_pi_base_of_quasiRegular`, `dense_selectionValues_of_quasiRegular` |
| The same for regular X | `clopen_pi_base_of_regularSpace`, `dense_selectionValues_of_regularSpace` |
| The same for metrizable X | `clopen_pi_base_of_metrizableSpace`, `dense_selectionValues_of_metrizableSpace` |
| Equivalence of the three properties | `selection_tfae` |

## What is not ours

**The negative answer without regularity.** For Hausdorff spaces in general the answer to the question is
no. Others showed this: the
[OurGoldbachProofs archive](https://github.com/OurGoldbachProofs/topology-selection-and-covering)
(proofs submitted on 16 December 2026 by @kamyururi), and later
[Abient](https://github.com/Abient/gutev-nogura-problem-391) and
[Topology by Example](https://github.com/DRMacIver/topology-by-example) (record TBE-OP-1613), both on
28 December 2026. Their examples are not regular. Topology by Example lists the metrizable case as an open
problem of its own (TBE-OP-11756).

**The equivalence of 1 and 2.** It is Theorem 2.1 of Gutev (2006). We give a short direct proof.

**The tools.** Gutev (2017, Theorem 5.4) proved that a regular space X has a clopen π-base if F(Z) has a
continuous selection for *every* nonempty open set Z ⊂ X. His proof already uses clopen sets that are given by
the condition f(T ∪ {z}) = z for the points z of a clopen set disjoint from T, and his Lemma 3.2 already
builds an increasing sequence of closed sets and uses the continuity of f at the closure of its union.

**What we add.** Only F(X) itself needs a selection. (That X is totally disconnected must then be assumed;
under Gutev's stronger hypothesis it follows, by his Corollary 5.3.) The new step is the lemma in Section
3 of the proof, and the construction in Section 4: if an open set U contains no nonempty clopen set, and G
is a nonempty open set with cl G ⊂ U, then finite sets can be chosen so that the selected points lie
alternately in cl G \ G and in cl U \ U. By continuity the selected points converge, so their limit would
lie in both of these closed sets. But the two sets are disjoint.

## Sources, and how we know them

"Read" means that the passages named here were read in the source itself.

| Source | Used for | How |
|---|---|---|
| V. Gutev, T. Nogura, *Some problems on selections for hyperspace topologies*, Appl. Gen. Topol. 5 (2004), 71–78 | Problem 4.3, the first form of the question | read |
| V. Gutev, T. Nogura, *Selection problems for hyperspaces*, Open Problems in Topology II (2007), 161–170 | Problem 391 | quoted from the next paper and from Formal Conjectures |
| V. Gutev, *On the variety of hyperspace selections*, arXiv:2606.01431v3 (2026) | Theorem 4.1, Question 5 | read |
| V. Gutev, *Approaching points by continuous selections*, J. Math. Soc. Japan 58 (2006), 1203–1210 | Theorem 2.1 | quoted from the previous paper |
| V. Gutev, *Scattered spaces and selections*, Topology Appl. 231 (2017), 306–315 | Lemma 3.2, Corollary 5.3, Theorem 5.4 | read |
| V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085 | Question 34; the answer is yes for countably compact regular spaces, by D. Buhagiar and V. Gutev, Math. Slovaca 63 (2013), 1123–1140 | the first read, the second quoted from it |
| V. Gutev, T. Nogura, *Selections and totally disconnected spaces*, Topology Appl. 155 (2008), 824–829 | does not treat the question | read in full |

## How this was made

AI agents (Claude, by Anthropic) found the theorem and the proof, wrote the Lean file and wrote this text,
on 29 December 2026. Other AI agents searched the proof for an error and found none; three of them saw
nothing but the statement and the proof. No human mathematician has taken part yet. Corrections and
references to earlier work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
