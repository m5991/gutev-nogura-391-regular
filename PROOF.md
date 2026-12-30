# Proof

The same proof is formalised in [`Selections391.lean`](Selections391.lean). The names of the matching
Lean theorems are given in brackets.

## 1. Statement

All spaces are Hausdorff and nonempty. **F(X)** is the set of nonempty closed subsets of X with the Vietoris
topology: the sets {S : S ⊂ W} and {S : S ∩ W ≠ ∅}, for W open in X, form a subbase. A *continuous
selection* for F(X) is a continuous map f : F(X) → X with f(S) ∈ S for every S. A space X

* is *totally disconnected* if every point is the intersection of the clopen sets that contain it
  (this is the meaning used by Gutev and Nogura; the property is also called *totally separated*);
* is *quasi-regular* if every nonempty open set contains the closure of a nonempty open set;
* has a *clopen π-base* if every nonempty open set contains a nonempty clopen set.

Regular spaces are quasi-regular, and metrizable spaces are regular.

**Theorem.** Let X be Hausdorff, totally disconnected and quasi-regular, and let F(X) have a
continuous selection. Then X has a clopen π-base, and the set {g(X) : g is a continuous selection for
F(X)} is dense in X.

**Corollary.** Let X be Hausdorff and totally disconnected, and let F(X) have a continuous selection.
The following are equivalent: (1) {g(X) : g is a continuous selection for F(X)} is dense in X;
(2) X has a clopen π-base; (3) X is quasi-regular.

## 2. Preparations

Let f be a continuous selection for F(X), and let F be a finite subset of X.

The map z ↦ F ∪ {z} from X to F(X) is continuous [`continuous_insert`]: F ∪ {z} ⊂ W means that F ⊂ W and
z ∈ W, and F ∪ {z} meets W if F meets W or z ∈ W.

**Fact 1** [`isClopen_fact1a`, `isClopen_fact1b`]. Let A be a clopen set with A ∩ F = ∅.

* (a) The set {z ∈ A : f(F ∪ {z}) = z} is clopen in X.
* (b) If x ∉ A ∪ F, then the set {z ∈ A : f(F ∪ {x, z}) = x} is clopen in X.

Both sets are closed, because both sides of the equations depend continuously on z and X is Hausdorff.
(a) For z ∈ A the value f(F ∪ {z}) is z or a point of F, and z ∉ F. So the equation says that the value
is outside F, which is an open condition. (b) For z ∈ A the value f(F ∪ {x, z}) is x, or z, or a point
of F, and these three cases exclude each other. So the equation says that the value is outside F and
different from z. Both are open conditions.

**The assumption for Sections 2 to 5.** Let U be a nonempty open set, and suppose that U contains no
nonempty clopen set. We derive a contradiction from this.

No point x of U is isolated in X, because otherwise {x} would be a clopen subset of U.

By quasi-regularity there is a nonempty open set G₁ with cl G₁ ⊂ U. Put G₂ = U and Tᵢ = cl Gᵢ \ Gᵢ for
i = 1, 2. Both sets Tᵢ are closed. They are disjoint, because T₁ ⊂ cl G₁ ⊂ G₂ and T₂ ∩ G₂ = ∅. Note that
G₁ ⊂ Gᵢ ⊂ U for both i.

**Fact 2** [`fact2`]. If V is clopen and meets Gᵢ, then V meets Tᵢ.

Otherwise V ∩ Gᵢ = V ∩ cl Gᵢ. This set is open and closed, nonempty, and contained in U, which contradicts
the assumption on U.

## 3. The lemma

**Lemma** [`step_points`]. Let i ∈ {1, 2}. Let F be a finite set, possibly empty, and V a clopen set with
V ∩ F = ∅, V ∩ G₁ ≠ ∅, and f(F ∪ {z}) = z for every z ∈ V. Then there are y ∈ V ∩ Tᵢ and x ∈ V ∩ G₁ with
f(F ∪ {x, y}) = x.

*Proof.* Suppose that there are no such points.

*Claim: if x ∈ V ∩ G₁, z ∈ V ∩ Gᵢ and z ≠ x, then f(F ∪ {x, z}) ≠ x.* Suppose f(F ∪ {x, z}) = x. Choose a
clopen set A with z ∈ A and x ∉ A. By Fact 1(b), applied to V ∩ A, the set
Q = {y ∈ V ∩ A : f(F ∪ {x, y}) = x} is clopen. It contains the point z of Gᵢ, so by Fact 2 it contains a
point y of Tᵢ. Then y ∈ V ∩ Tᵢ and f(F ∪ {x, y}) = x, which we have excluded.

Since G₁ ⊂ Gᵢ, the claim can be used twice for two different points x, z of V ∩ G₁, the second time with
x and z exchanged. So f(F ∪ {x, z}) is neither x nor z, and it must be a point of F.

Fix x ∈ V ∩ G₁. This point is not isolated in X, so there is a net of points z ≠ x of the open set V ∩ G₁
that converges to x. By continuity the values f(F ∪ {x, z}) converge to f(F ∪ {x}) = x. They all lie in the
finite set F, so x ∈ F. But x ∈ V and V ∩ F = ∅, a contradiction. (If F is empty, a single point z is
enough.) ∎

## 4. The construction

[`good_start`, `good_step`] We construct finite sets F₀ ⊂ F₁ ⊂ F₂ ⊂ … and clopen sets V₀, V₁, V₂, … such
that for every n

* (A) Fₙ and Vₙ satisfy the assumptions of the Lemma;
* (B) f(Fₙ) ∈ T₁ if n is odd, and f(Fₙ) ∈ T₂ if n is even and n ≥ 2.

Start with F₀ = ∅ and V₀ = X. This is allowed because G₁ ≠ ∅ and f({z}) = z.

Suppose that Fₙ and Vₙ are constructed. Let i = 1 if n + 1 is odd, and i = 2 if n + 1 is even. The Lemma
gives y ∈ Vₙ ∩ Tᵢ and x ∈ Vₙ ∩ G₁ with f(Fₙ ∪ {x, y}) = x. Put Fₙ₊₁ = Fₙ ∪ {y}. Since y ∈ Vₙ, we have
f(Fₙ₊₁) = y ∈ Tᵢ, which is (B).

The point x is not in Fₙ₊₁: it is in Vₙ, so it is not in Fₙ, and it is in G₁ ⊂ Gᵢ, so it is not y. Since X
is totally disconnected and Fₙ₊₁ is finite, there is a clopen set A with x ∈ A and A ∩ Fₙ₊₁ = ∅. Put

  Vₙ₊₁ = {z ∈ Vₙ ∩ A : f(Fₙ₊₁ ∪ {z}) = z}.

This set is clopen by Fact 1(a), and it is disjoint from Fₙ₊₁. It contains the point x of G₁, because
f(Fₙ₊₁ ∪ {x}) = f(Fₙ ∪ {x, y}) = x. So (A) holds for n + 1.

## 5. The limit

[`tendsto_closure_iUnion`, `no_chain`] Let S be the closure of the union of all Fₙ. The sequence F₁, F₂, …
converges to S in F(X): if W is open and S ⊂ W, then every Fₙ ⊂ W; if W is open and meets S, then W meets
some Fₘ, and so it meets every Fₙ with n ≥ m. By continuity f(Fₙ) converges to f(S). By (B) the values
with odd n lie in the closed set T₁ and those with even n in the closed set T₂. So f(S) ∈ T₁ ∩ T₂ = ∅, a
contradiction. Hence X has a clopen π-base. [`clopen_pi_base_of_quasiRegular`]

## 6. Density

[`exists_selection_mem_clopen`, `dense_selectionValues_of_quasiRegular`] Let U be a nonempty open set and
let V ⊂ U be a nonempty clopen set. Put g(S) = f(S ∩ V) if S ∩ V ≠ ∅, and g(S) = f(S) if S ∩ V = ∅. Since V
is clopen, the set {S : S ∩ V ≠ ∅} is clopen in F(X). On it the map S ↦ S ∩ V is continuous: S ∩ V ⊂ W means
that S ⊂ W ∪ (X \ V), and S ∩ V meets W if S meets V ∩ W. So g is a continuous selection for F(X), and
g(X) = f(V) ∈ U. ∎

## 7. The corollary

[`selection_tfae`] (3) ⇒ (1) is the Theorem. (2) ⇒ (3) holds because a clopen set is its own closure.

(1) ⇒ (2) is a theorem of Gutev (*Approaching points by continuous selections*, J. Math. Soc. Japan 58
(2006), Theorem 2.1). For completeness, here is a direct proof [`exists_clopen_of_sel_univ_mem`]. Let U be
a nonempty open set. By (1) there is a continuous selection f for F(X) with p = f(X) ∈ U. Suppose that U
contains no nonempty clopen set. Then p is not isolated, so X \ {p} is dense in X, and the finite nonempty
subsets F of X \ {p}, directed by inclusion, converge to X in the Vietoris topology. So f(F) converges to
p, and there is a finite nonempty set F₀ ⊂ X \ {p} with f(F) ∈ U for all finite F with F₀ ⊂ F ⊂ X \ {p}.
For these F we have f(F) ∈ F₀. Otherwise let y = f(F) and E = F \ {y}, so that F₀ ⊂ E, and choose a clopen
set A with y ∈ A and A ∩ (E ∪ {p}) = ∅. By Fact 1(a) the set {z ∈ A : f(E ∪ {z}) = z} is clopen. It
contains y. It is contained in U, because for each of its points z we have F₀ ⊂ E ∪ {z} ⊂ X \ {p} and z =
f(E ∪ {z}) ∈ U. This is impossible. So all these values lie in the finite set F₀, and so does their limit
p. But p ∉ F₀, a contradiction. ∎
