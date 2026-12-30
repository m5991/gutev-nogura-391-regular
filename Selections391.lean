import Mathlib

/-!
# Continuous selections and clopen π-bases in quasi-regular spaces

`F(X)` is the set of nonempty closed subsets of a space `X` with the Vietoris topology. A continuous
selection for `F(X)` is a continuous map `f : F(X) → X` with `f S ∈ S` for every `S`.

Main theorem (`clopen_pi_base_of_quasiRegular`, `dense_selectionValues_of_quasiRegular`). Let `X` be
a Hausdorff space in which every point is the intersection of the clopen sets containing it, and let
`F(X)` have a continuous selection. If `X` is quasi-regular (every nonempty open set contains the
closure of a nonempty open set), then every nonempty open set contains a nonempty clopen set, and
the values `f X` of the continuous selections `f` are dense in `X`.

Regular spaces, and so metrizable spaces, are quasi-regular. This answers, for these spaces, the
question of V. Gutev and T. Nogura (*Selection problems for hyperspaces*, Open Problems in Topology
II, Questions 12 and 13, Problem 391 of the book), which V. Gutev (arXiv:2606.01431v3, Question 5)
calls open "even in the special case of (separable) metrizable spaces".

`selection_tfae`. For the spaces of the question, dense values, clopen π-base and quasi-regularity are
equivalent. The equivalence of the first two is a known theorem of Gutev (J. Math. Soc. Japan 58
(2006), Theorem 2.1); a direct proof is included.

Everything is proved from Mathlib. The last lines print the axioms used.
-/

/-! ## Definitions

The next four definitions are copied unchanged from google-deepmind/formal-conjectures (Apache
License 2.0), `FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`. -/

open TopologicalSpace Set

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def closedFamily (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {s | s.Nonempty ∧ IsClosed s}

def selectionValues (X : Type*) [TopologicalSpace X] : Set X :=
  {x | ∃ f, IsSelection (closedFamily X) f ∧ f univ = x}

/-- Quasi-regular: every nonempty open set contains the closure of a nonempty open set. -/
def QuasiRegular (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ closure V ⊆ U

/-! ## Proof of the main theorem

The steps follow the written proof: `isClopen_fact2a`, `isClopen_fact2b`, `fact1`, `step_points` (the
lemma), `good_step` (one step of the construction), `no_chain` (the limit). The written proof uses
finite sets `F`; here `F` is only assumed to be closed. -/

namespace Selections391

section
attribute [local instance] TopologicalSpace.vietoris
variable {X : Type*} [TopologicalSpace X]

/-- `z ↦ F ∪ {z}` is continuous into the Vietoris hyperspace. -/
theorem continuous_insert (F : Set X) : Continuous (fun z : X => insert z F) := by
  have h : Continuous (fun z : X => (({z} : Set X), F)) :=
    TopologicalSpace.vietoris.continuous_singleton.prodMk continuous_const
  exact TopologicalSpace.vietoris.continuous_union.comp h

variable {f : Set X → X}

theorem insert_mem_closedFamily [T1Space X] {F : Set X} (hF : IsClosed F) (z : X) :
    insert z F ∈ closedFamily X := by
  refine ⟨insert_nonempty _ _, ?_⟩
  rw [insert_eq]
  exact isClosed_singleton.union hF

/-- `z ↦ f (F ∪ {z})` is continuous. -/
theorem continuous_sel_insert [T1Space X] (hf : IsSelection (closedFamily X) f)
    {F : Set X} (hF : IsClosed F) : Continuous (fun z : X => f (insert z F)) :=
  hf.1.comp_continuous (continuous_insert F) (insert_mem_closedFamily hF)

theorem sel_insert_mem [T1Space X] (hf : IsSelection (closedFamily X) f)
    {F : Set X} (hF : IsClosed F) (z : X) : f (insert z F) ∈ insert z F :=
  hf.2 _ (insert_mem_closedFamily hF z)

/-- Fact 2, first half. -/
theorem isClopen_fact2a [T2Space X] (hf : IsSelection (closedFamily X) f)
    {F A : Set X} (hF : IsClosed F) (hA : IsClopen A) (hAF : Disjoint A F) :
    IsClopen {z | z ∈ A ∧ f (insert z F) = z} := by
  have hc := continuous_sel_insert hf hF
  constructor
  · exact hA.isClosed.inter (isClosed_eq hc continuous_id)
  · have h : {z | z ∈ A ∧ f (insert z F) = z} = A ∩ (fun z => f (insert z F)) ⁻¹' Fᶜ := by
      ext z
      constructor
      · rintro ⟨hz, h⟩
        refine ⟨hz, ?_⟩
        change f (insert z F) ∉ F
        rw [h]
        exact disjoint_left.1 hAF hz
      · rintro ⟨hz, h⟩
        exact ⟨hz, (sel_insert_mem hf hF z).resolve_right h⟩
    rw [h]
    exact hA.isOpen.inter (hF.isOpen_compl.preimage hc)

/-- Fact 2, second half. -/
theorem isClopen_fact2b [T2Space X] (hf : IsSelection (closedFamily X) f)
    {F A : Set X} (hF : IsClosed F) (hA : IsClopen A) {x : X} (hxA : x ∉ A) (hxF : x ∉ F) :
    IsClopen {z | z ∈ A ∧ f (insert x (insert z F)) = x} := by
  have hF' : IsClosed (insert x F) := (insert_mem_closedFamily hF x).2
  have hc : Continuous (fun z : X => f (insert x (insert z F))) := by
    have := continuous_sel_insert hf hF'
    simpa only [insert_comm] using this
  constructor
  · exact hA.isClosed.inter (isClosed_eq hc continuous_const)
  · have h : {z | z ∈ A ∧ f (insert x (insert z F)) = x} =
        A ∩ ({z | f (insert x (insert z F)) ≠ z} ∩
          (fun z => f (insert x (insert z F))) ⁻¹' Fᶜ) := by
      ext z
      constructor
      · rintro ⟨hz, h⟩
        refine ⟨hz, ?_, ?_⟩
        · change f (insert x (insert z F)) ≠ z
          rw [h]
          rintro rfl
          exact hxA hz
        · change f (insert x (insert z F)) ∉ F
          rw [h]
          exact hxF
      · rintro ⟨hz, h1, h2⟩
        refine ⟨hz, ?_⟩
        rcases sel_insert_mem hf (insert_mem_closedFamily hF z).2 x with h | h | h
        · exact h
        · exact absurd h h1
        · exact absurd h h2
    rw [h]
    exact hA.isOpen.inter ((isOpen_ne_fun hc continuous_id).inter (hF.isOpen_compl.preimage hc))

/-- Fact 1: if `U` contains no nonempty clopen set and `closure G ⊆ U`, then every clopen set
which meets the open set `G` meets `closure G \ G`. -/
theorem fact1 {U G V : Set X} (hU : ∀ W ⊆ U, IsClopen W → ¬ W.Nonempty) (hG : IsOpen G)
    (hGU : closure G ⊆ U) (hV : IsClopen V) (hVG : (V ∩ G).Nonempty) :
    (V ∩ (closure G \ G)).Nonempty := by
  by_contra h
  have hsub : V ∩ closure G ⊆ V ∩ G := by
    rintro z ⟨hzV, hzG⟩
    refine ⟨hzV, ?_⟩
    by_contra hz
    exact h ⟨z, hzV, hzG, hz⟩
  have heq : V ∩ G = V ∩ closure G :=
    Subset.antisymm (inter_subset_inter_right _ subset_closure) hsub
  refine hU (V ∩ G) ?_ ⟨?_, hV.isOpen.inter hG⟩ hVG
  · exact inter_subset_right.trans (subset_closure.trans hGU)
  · rw [heq]
    exact hV.isClosed.inter isClosed_closure

/-- The Lemma of the paper proof (for closed `F`). -/
theorem step_points [T2Space X] [TotallySeparatedSpace X] (hf : IsSelection (closedFamily X) f)
    {U G H F V : Set X} (hU : ∀ W ⊆ U, IsClopen W → ¬ W.Nonempty) (hG : IsOpen G)
    (hGU : closure G ⊆ U) (hH : IsOpen H) (hHG : H ⊆ G) (hF : IsClosed F) (hV : IsClopen V)
    (hVF : Disjoint V F) (hfix : ∀ z ∈ V, f (insert z F) = z) (hVH : (V ∩ H).Nonempty) :
    ∃ y ∈ V ∩ (closure G \ G), ∃ x ∈ V ∩ H, f (insert x (insert y F)) = x := by
  by_contra hcon
  -- no value at `x` for `z ∈ V ∩ G`
  have claim1 : ∀ x ∈ V ∩ H, ∀ z ∈ V ∩ G, z ≠ x → f (insert x (insert z F)) ≠ x := by
    intro x hx z hz hzx hval
    obtain ⟨A, hA, hzA, hxA⟩ := exists_isClopen_of_totally_separated hzx
    have hQ := isClopen_fact2b hf hF (hV.inter hA) (x := x) (fun h => hxA h.2)
      (disjoint_left.1 hVF hx.1)
    obtain ⟨y, ⟨⟨hyV, -⟩, hy⟩, hyT⟩ := fact1 hU hG hGU hQ ⟨z, ⟨⟨hz.1, hzA⟩, hval⟩, hz.2⟩
    exact hcon ⟨y, ⟨hyV, hyT⟩, x, hx, hy⟩
  -- so for distinct points of `V ∩ H` the value lies in `F`
  have claim2 : ∀ x ∈ V ∩ H, ∀ z ∈ V ∩ H, z ≠ x → f (insert x (insert z F)) ∈ F := by
    intro x hx z hz hzx
    rcases sel_insert_mem hf (insert_mem_closedFamily hF z).2 x with h | h | h
    · exact absurd h (claim1 x hx z ⟨hz.1, hHG hz.2⟩ hzx)
    · rw [insert_comm] at h
      exact absurd h (claim1 z hz x ⟨hx.1, hHG hx.2⟩ hzx.symm)
    · exact h
  obtain ⟨x, hx⟩ := hVH
  have hc : Continuous (fun z : X => f (insert z (insert x F))) :=
    continuous_sel_insert hf (insert_mem_closedFamily hF x).2
  -- the point `x` is isolated, a contradiction
  have hsing : (V ∩ H) ∩ (fun z : X => f (insert z (insert x F))) ⁻¹' Fᶜ = {x} := by
    ext z
    constructor
    · rintro ⟨hz, hzF⟩
      by_contra hzx
      refine hzF ?_
      change f (insert z (insert x F)) ∈ F
      rw [insert_comm]
      exact claim2 x hx z hz hzx
    · rintro rfl
      refine ⟨hx, ?_⟩
      change f (insert z (insert z F)) ∉ F
      rw [insert_eq_of_mem (mem_insert z F), hfix z hx.1]
      exact disjoint_left.1 hVF hx.1
  have hopen : IsOpen ({x} : Set X) := by
    rw [← hsing]
    exact (hV.isOpen.inter hH).inter (hF.isOpen_compl.preimage hc)
  exact hU {x} (singleton_subset_iff.2 (hGU (subset_closure (hHG hx.2))))
    ⟨isClosed_singleton, hopen⟩ (singleton_nonempty x)

/-- The state of the inductive construction. -/
structure Good (f : Set X → X) (H F V : Set X) : Prop where
  closed : IsClosed F
  clopen : IsClopen V
  disj : Disjoint V F
  fix : ∀ z ∈ V, f (insert z F) = z
  meets : (V ∩ H).Nonempty

theorem good_start [T2Space X] (hf : IsSelection (closedFamily X) f) {H : Set X}
    (hH : H.Nonempty) : Good f H ∅ univ where
  closed := isClosed_empty
  clopen := isClopen_univ
  disj := disjoint_empty _
  fix z _ := by
    rcases sel_insert_mem hf isClosed_empty z with h | h
    · exact h
    · exact absurd h (notMem_empty _)
  meets := by simpa using hH

/-- One step of the inductive construction. -/
theorem good_step [T2Space X] [TotallySeparatedSpace X] (hf : IsSelection (closedFamily X) f)
    {U G H F V : Set X} (hU : ∀ W ⊆ U, IsClopen W → ¬ W.Nonempty) (hG : IsOpen G)
    (hGU : closure G ⊆ U) (hH : IsOpen H) (hHG : H ⊆ G) (h : Good f H F V) :
    ∃ F' V' : Set X, Good f H F' V' ∧ F ⊆ F' ∧ F'.Nonempty ∧ f F' ∈ closure G \ G := by
  obtain ⟨y, hy, x, hx, hxy⟩ :=
    step_points hf hU hG hGU hH hHG h.closed h.clopen h.disj h.fix h.meets
  have hyx : y ≠ x := by
    rintro rfl
    exact hy.2.2 (hHG hx.2)
  obtain ⟨B, hB, hyB, hxB⟩ := exists_isClopen_of_totally_separated hyx
  have hF' : IsClosed (insert y F) := (insert_mem_closedFamily h.closed y).2
  have hA : IsClopen (V \ B) := h.clopen.diff hB
  have hAF : Disjoint (V \ B) (insert y F) := by
    rw [disjoint_left]
    rintro z ⟨hzV, hzB⟩ (rfl | hzF)
    · exact hzB hyB
    · exact disjoint_left.1 h.disj hzV hzF
  refine ⟨insert y F, {z | z ∈ V \ B ∧ f (insert z (insert y F)) = z}, ⟨hF',
    isClopen_fact2a hf hF' hA hAF, ?_, fun z hz => hz.2, ⟨x, ⟨⟨hx.1, hxB⟩, hxy⟩, hx.2⟩⟩,
    subset_insert _ _, insert_nonempty _ _, ?_⟩
  · exact hAF.mono_left fun z hz => hz.1
  · rw [h.fix y hy.1]
    exact hy.2

open Filter Topology in
/-- An increasing family of sets converges to the closure of its union in the Vietoris
topology. -/
theorem tendsto_closure_iUnion {ι : Type*} [Preorder ι] {F : ι → Set X} (hF : Monotone F) :
    Tendsto F atTop (𝓝 (closure (⋃ n, F n))) := by
  rw [TopologicalSpace.tendsto_nhds_generateFrom_iff]
  rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩) hS
  · exact Eventually.of_forall fun n =>
      ((subset_iUnion F n).trans subset_closure).trans hS
  · obtain ⟨x, hx, hxU⟩ := hS
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hx U hU hxU
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    filter_upwards [eventually_ge_atTop n] with m hm
    exact ⟨y, hF hm hn, hyU⟩

open Filter Topology in
/-- The inductive construction and the limit argument: an open set `U` without nonempty clopen
subsets cannot contain `H ⊆ G₁ ⊆ closure G₁ ⊆ G₂ ⊆ closure G₂ ⊆ U`. -/
theorem no_chain [T2Space X] [TotallySeparatedSpace X] (hf : IsSelection (closedFamily X) f)
    {U G₁ G₂ H : Set X} (hU : ∀ W ⊆ U, IsClopen W → ¬ W.Nonempty)
    (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂) (h₁₂ : closure G₁ ⊆ G₂) (h₂U : closure G₂ ⊆ U)
    (hH : IsOpen H) (hHn : H.Nonempty) (hHG : H ⊆ G₁) : False := by
  -- the two open sets are used alternately
  let G : ℕ → Set X := fun n => if Even n then G₁ else G₂
  have hGo : ∀ n, IsOpen (G n) := fun n => by
    dsimp only [G]; split_ifs <;> assumption
  have hGU : ∀ n, closure (G n) ⊆ U := fun n => by
    dsimp only [G]
    split_ifs
    · exact h₁₂.trans (subset_closure.trans h₂U)
    · exact h₂U
  have hHGn : ∀ n, H ⊆ G n := fun n => by
    dsimp only [G]
    split_ifs
    · exact hHG
    · exact hHG.trans (subset_closure.trans h₁₂)
  have step : ∀ (n : ℕ) (p : {p : Set X × Set X // Good f H p.1 p.2}),
      ∃ q : {p : Set X × Set X // Good f H p.1 p.2},
        p.1.1 ⊆ q.1.1 ∧ q.1.1.Nonempty ∧ f q.1.1 ∈ closure (G n) \ G n := by
    rintro n ⟨⟨F, V⟩, hp⟩
    obtain ⟨F', V', hq, h1, h2, h3⟩ := good_step hf hU (hGo n) (hGU n) hH (hHGn n) hp
    exact ⟨⟨⟨F', V'⟩, hq⟩, h1, h2, h3⟩
  choose next hsub hne hval using step
  let s : ℕ → {p : Set X × Set X // Good f H p.1 p.2} :=
    fun n => Nat.rec ⟨⟨∅, univ⟩, good_start hf hHn⟩ next n
  have hs : ∀ n, s (n + 1) = next n (s n) := fun n => rfl
  let F : ℕ → Set X := fun n => (s n).1.1
  have hmono : Monotone F := monotone_nat_of_le_succ fun n => by
    change (s n).1.1 ⊆ (s (n + 1)).1.1
    rw [hs]
    exact hsub n (s n)
  have hFmem : ∀ n, F (n + 1) ∈ closedFamily X := fun n => by
    refine ⟨?_, (s (n + 1)).2.closed⟩
    change (s (n + 1)).1.1.Nonempty
    rw [hs]
    exact hne n (s n)
  have hFval : ∀ n, f (F (n + 1)) ∈ closure (G n) \ G n := fun n => by
    change f (s (n + 1)).1.1 ∈ _
    rw [hs]
    exact hval n (s n)
  have hSmem : closure (⋃ n, F n) ∈ closedFamily X := by
    obtain ⟨x, hx⟩ := (hFmem 0).1
    exact ⟨⟨x, subset_closure (mem_iUnion.2 ⟨1, hx⟩)⟩, isClosed_closure⟩
  have hlim : Tendsto (fun n => f (F (n + 1))) atTop (𝓝 (f (closure (⋃ n, F n)))) := by
    refine (hf.1 _ hSmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (tendsto_closure_iUnion hmono).comp (tendsto_add_atTop_nat 1)
    · exact Eventually.of_forall hFmem
  have hclosed : ∀ G : Set X, IsOpen G → IsClosed (closure G \ G) := fun G hG => by
    rw [sdiff_eq]
    exact isClosed_closure.inter hG.isClosed_compl
  have hmem₁ : f (closure (⋃ n, F n)) ∈ closure G₁ \ G₁ := by
    refine (hclosed G₁ hG₁).mem_of_tendsto
      (hlim.comp (tendsto_id.const_mul_atTop' (r := 2) two_pos)) (Eventually.of_forall fun n => ?_)
    have h := hFval (2 * n)
    have hG : G (2 * n) = G₁ := ite_eq_left (even_two_mul n)
    rwa [hG] at h
  have hmem₂ : f (closure (⋃ n, F n)) ∈ closure G₂ \ G₂ := by
    refine (hclosed G₂ hG₂).mem_of_tendsto
      (hlim.comp ((tendsto_add_atTop_nat 1).comp (tendsto_id.const_mul_atTop' (r := 2) two_pos)))
      (Eventually.of_forall fun n => ?_)
    have h := hFval (2 * n + 1)
    have hG : G (2 * n + 1) = G₂ := ite_eq_right (by simp)
    rwa [hG] at h
  exact hmem₂.2 (h₁₂ hmem₁.1)

/-- `S ↦ S ∩ V` is continuous in the Vietoris topology when `V` is clopen. -/
theorem continuous_inter_clopen {V : Set X} (hV : IsClopen V) :
    Continuous (fun S : Set X => S ∩ V) := by
  rw [TopologicalSpace.vietoris.continuous_iff]
  constructor
  · intro W hW
    have h : (fun S : Set X => S ∩ V) ⁻¹' W.powerset = (Vᶜ ∪ W).powerset := by
      ext S
      exact inter_subset S V W
    rw [h]
    exact (hV.compl.isOpen.union hW).powerset_vietoris
  · intro W hW
    have h : (fun S : Set X => S ∩ V) ⁻¹' W.powerset = (Vᶜ ∪ W).powerset := by
      ext S
      exact inter_subset S V W
    rw [h]
    exact (hV.compl.isClosed.union hW).powerset_vietoris

open Classical in
/-- If `V` is clopen and nonempty, there is a continuous selection whose value at the whole space
lies in `V`. -/
theorem exists_selection_mem_clopen (hf : IsSelection (closedFamily X) f) {V : Set X}
    (hV : IsClopen V) (hVn : V.Nonempty) :
    ∃ g, IsSelection (closedFamily X) g ∧ g univ ∈ V := by
  let P : Set (Set X) := {S | (S ∩ V).Nonempty}
  have hP : IsClopen P :=
    ⟨TopologicalSpace.vietoris.isClosed_inter_nonempty_of_isClosed hV.isClosed,
      TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen hV.isOpen⟩
  have hmaps : ∀ S ∈ closedFamily X ∩ P, S ∩ V ∈ closedFamily X := fun S hS =>
    ⟨hS.2, hS.1.2.inter hV.isClosed⟩
  let g : Set X → X := fun S => if (S ∩ V).Nonempty then f (S ∩ V) else f S
  have hg₁ : ∀ S, (S ∩ V).Nonempty → g S = f (S ∩ V) := fun S hS => ite_eq_left hS
  have hg₂ : ∀ S, ¬ (S ∩ V).Nonempty → g S = f S := fun S hS => ite_eq_right hS
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    by_cases hSV : (S ∩ V).Nonempty
    · have h1 : ContinuousWithinAt (fun S => f (S ∩ V)) (closedFamily X ∩ P) S :=
        ContinuousWithinAt.comp (t := closedFamily X) (hf.1 _ (hmaps S ⟨hS, hSV⟩))
          (continuous_inter_clopen hV).continuousWithinAt hmaps
      have h2 : ContinuousWithinAt g (closedFamily X ∩ P) S :=
        h1.congr (fun T hT => hg₁ T hT.2) (hg₁ S hSV)
      exact (continuousWithinAt_inter (hP.isOpen.mem_nhds hSV)).1 h2
    · have h1 : ContinuousWithinAt f (closedFamily X ∩ Pᶜ) S :=
        (hf.1 S hS).mono inter_subset_left
      have h2 : ContinuousWithinAt g (closedFamily X ∩ Pᶜ) S :=
        h1.congr (fun T hT => hg₂ T hT.2) (hg₂ S hSV)
      exact (continuousWithinAt_inter (hP.compl.isOpen.mem_nhds hSV)).1 h2
  · intro S hS
    by_cases hSV : (S ∩ V).Nonempty
    · rw [hg₁ S hSV]
      exact inter_subset_left (hf.2 _ (hmaps S ⟨hS, hSV⟩))
    · rw [hg₂ S hSV]
      exact hf.2 S hS
  · have hu : (univ ∩ V).Nonempty := by rwa [univ_inter]
    rw [hg₁ univ hu]
    exact inter_subset_right (hf.2 _ ⟨hu, isClosed_univ.inter hV.isClosed⟩)

/-- In a totally separated space a point outside a finite set has a clopen neighbourhood which
misses the finite set. -/
theorem exists_isClopen_disjoint_finite [TotallySeparatedSpace X] {F : Set X} (hF : F.Finite)
    {y : X} (hy : y ∉ F) : ∃ A : Set X, IsClopen A ∧ y ∈ A ∧ Disjoint A F := by
  have h : ∀ w ∈ F, ∃ A : Set X, IsClopen A ∧ y ∈ A ∧ w ∈ Aᶜ := fun w hw =>
    exists_isClopen_of_totally_separated (fun h => hy (h ▸ hw))
  choose! A hA hyA hwA using h
  refine ⟨⋂ w ∈ F, A w, hF.isClopen_biInter hA, mem_iInter₂.2 hyA, ?_⟩
  rw [disjoint_left]
  intro w hw hwF
  exact hwA w hwF (mem_iInter₂.1 hw w hwF)

open Filter Topology in
/-- An open set which contains the value `f univ` of some continuous selection `f` contains a
nonempty clopen set. No regularity is needed here. -/
theorem exists_clopen_of_sel_univ_mem [T2Space X] [TotallySeparatedSpace X]
    (hf : IsSelection (closedFamily X) f) {U : Set X} (hU : IsOpen U) (hfU : f univ ∈ U) :
    ∃ V ⊆ U, IsClopen V ∧ V.Nonempty := by
  by_contra hcon
  obtain ⟨p, hp⟩ : ∃ p, p = f univ := ⟨_, rfl⟩
  rw [← hp] at hfU
  -- `p` is not isolated
  have hiso : ¬ IsOpen ({p} : Set X) := fun h =>
    hcon ⟨{p}, singleton_subset_iff.2 hfU, ⟨isClosed_singleton, h⟩, singleton_nonempty p⟩
  have hdense : Dense ({p}ᶜ : Set X) := dense_compl_singleton_iff_not_open.2 hiso
  -- the finite subsets of the complement of `p`
  let F : Finset ({p}ᶜ : Set X) → Set X := fun i => Subtype.val '' (i : Set ({p}ᶜ : Set X))
  have hFfin : ∀ i, (F i).Finite := fun i => i.finite_toSet.image _
  have hFp : ∀ i, p ∉ F i := by
    rintro i ⟨x, -, hx⟩
    exact x.2 hx
  have hmono : Monotone F := fun i j hij => image_mono (Finset.coe_subset.2 hij)
  have hunion : closure (⋃ i, F i) = univ := by
    refine (hdense.mono fun x hx => ?_).closure_eq
    exact mem_iUnion.2 ⟨{⟨x, hx⟩}, ⟨x, hx⟩, by simp, rfl⟩
  obtain ⟨q, hq⟩ : ({p}ᶜ : Set X).Nonempty := by
    have : Nonempty X := ⟨p⟩
    exact hdense.nonempty
  have hmem : ∀ᶠ i in atTop, F i ∈ closedFamily X := by
    filter_upwards [eventually_ge_atTop ({⟨q, hq⟩} : Finset ({p}ᶜ : Set X))] with i hi
    exact ⟨⟨q, hmono hi ⟨⟨q, hq⟩, by simp, rfl⟩⟩, (hFfin i).isClosed⟩
  have hlim : Tendsto (fun i => f (F i)) atTop (𝓝 p) := by
    have h := tendsto_closure_iUnion hmono
    rw [hunion] at h
    have h' := (hf.1 univ ⟨⟨p, mem_univ p⟩, isClosed_univ⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h, hmem⟩)
    rwa [← hp] at h'
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hmem.and (hlim.eventually (hU.mem_nhds hfU)))
  -- all later values lie in the finite set `F i₀`
  have key : ∀ i, i₀ ≤ i → f (F i) ∈ F i₀ := by
    classical
    intro i hi
    by_contra hy
    obtain ⟨y, hyi, hyv⟩ := hf.2 _ (hi₀ i hi).1
    have hyi₀ : y ∉ i₀ := fun h => hy (hyv ▸ ⟨y, h, rfl⟩)
    have hle : i₀ ≤ i.erase y := fun w hw =>
      Finset.mem_erase.2 ⟨fun h => hyi₀ (h ▸ hw), hi hw⟩
    have hins : ∀ w : ({p}ᶜ : Set X), insert (w : X) (F (i.erase y)) =
        F (insert w (i.erase y)) := fun w => by
      simp only [F, Finset.coe_insert, image_insert_eq]
    have hyF : (y : X) ∉ insert p (F (i.erase y)) := by
      rintro (h | ⟨w, hw, hwy⟩)
      · exact y.2 h
      · exact (Finset.mem_erase.1 hw).1 (Subtype.ext hwy)
    obtain ⟨A, hA, hyA, hAF⟩ := exists_isClopen_disjoint_finite ((hFfin _).insert p) hyF
    refine hcon ⟨_, ?_, isClopen_fact2a hf (hFfin (i.erase y)).isClosed hA
      (hAF.mono_right (subset_insert _ _)), ⟨(y : X), hyA, ?_⟩⟩
    · rintro w ⟨hwA, hw⟩
      have hwp : w ∈ ({p}ᶜ : Set X) := fun h =>
        disjoint_left.1 hAF hwA (mem_insert_iff.2 (Or.inl h))
      rw [← hw, hins ⟨w, hwp⟩]
      exact (hi₀ _ (hle.trans (Finset.subset_insert _ _))).2
    · rw [hins y, Finset.insert_erase hyi]
      exact hyv.symm
  exact hFp i₀ ((hFfin i₀).isClosed.mem_of_tendsto hlim (eventually_atTop.2 ⟨i₀, key⟩))

end
end Selections391

/-! ## Main theorem -/

/-- **Main theorem, first part.** In a quasi-regular Hausdorff totally separated space with a
continuous selection for the nonempty closed sets, every nonempty open set contains a nonempty
clopen set. -/
theorem clopen_pi_base_of_quasiRegular (X : Type*) [TopologicalSpace X] [T2Space X]
    [TotallySeparatedSpace X] (hq : QuasiRegular X) (h : HasSelection (closedFamily X)) :
    ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V ⊆ U, IsClopen V ∧ V.Nonempty := by
  intro U hU hUn
  by_contra hcon
  obtain ⟨f, hf⟩ := h
  obtain ⟨G₂, hG₂, hG₂n, h₂⟩ := hq U hU hUn
  obtain ⟨G₁, hG₁, hG₁n, h₁⟩ := hq G₂ hG₂ hG₂n
  exact Selections391.no_chain hf (fun W hW hWc hWn => hcon ⟨W, hW, hWc, hWn⟩) hG₁ hG₂ h₁ h₂ hG₁ hG₁n
    Subset.rfl

/-- **Main theorem, second part.** Under the same assumptions the values `f X` of the continuous
selections are dense in `X`. -/
theorem dense_selectionValues_of_quasiRegular (X : Type*) [TopologicalSpace X] [T2Space X]
    [TotallySeparatedSpace X] (hq : QuasiRegular X) (h : HasSelection (closedFamily X)) :
    Dense (selectionValues X) := by
  rw [dense_iff_inter_open]
  intro U hU hUn
  obtain ⟨V, hVU, hV, hVn⟩ := clopen_pi_base_of_quasiRegular X hq h U hU hUn
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg, hgV⟩ := Selections391.exists_selection_mem_clopen hf hV hVn
  exact ⟨g univ, hVU hgV, g, hg, rfl⟩

/-- A regular space is quasi-regular. -/
theorem quasiRegular_of_regularSpace (X : Type*) [TopologicalSpace X] [RegularSpace X] :
    QuasiRegular X := by
  rintro U hU ⟨x, hx⟩
  obtain ⟨t, ht, htc, htU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hx)
  exact ⟨interior t, isOpen_interior, ⟨x, mem_interior_iff_mem_nhds.2 ht⟩,
    (closure_minimal interior_subset htc).trans htU⟩

/-! ## Regular and metrizable spaces -/

theorem clopen_pi_base_of_regularSpace (X : Type*) [TopologicalSpace X] [T2Space X]
    [TotallySeparatedSpace X] [RegularSpace X] (h : HasSelection (closedFamily X)) :
    ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V ⊆ U, IsClopen V ∧ V.Nonempty :=
  clopen_pi_base_of_quasiRegular X (quasiRegular_of_regularSpace X) h

theorem dense_selectionValues_of_regularSpace (X : Type*) [TopologicalSpace X] [T2Space X]
    [TotallySeparatedSpace X] [RegularSpace X] (h : HasSelection (closedFamily X)) :
    Dense (selectionValues X) :=
  dense_selectionValues_of_quasiRegular X (quasiRegular_of_regularSpace X) h

theorem clopen_pi_base_of_metrizableSpace (X : Type*) [TopologicalSpace X] [MetrizableSpace X]
    [TotallySeparatedSpace X] (h : HasSelection (closedFamily X)) :
    ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V ⊆ U, IsClopen V ∧ V.Nonempty :=
  clopen_pi_base_of_regularSpace X h

theorem dense_selectionValues_of_metrizableSpace (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] [TotallySeparatedSpace X] (h : HasSelection (closedFamily X)) :
    Dense (selectionValues X) :=
  dense_selectionValues_of_regularSpace X h

/-! ## The three properties are equivalent -/

/-- The converse direction (Gutev 2006, Theorem 2.1), without any regularity: if the values `f univ` of the continuous
selections are dense, then every nonempty open set contains a nonempty clopen set. -/
theorem clopen_pi_base_of_dense_selectionValues (X : Type*) [TopologicalSpace X] [T2Space X]
    [TotallySeparatedSpace X] (hd : Dense (selectionValues X)) :
    ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V ⊆ U, IsClopen V ∧ V.Nonempty := by
  intro U hU hUn
  obtain ⟨_, hxU, f, hf, rfl⟩ := hd.inter_open_nonempty U hU hUn
  exact Selections391.exists_clopen_of_sel_univ_mem hf hU hxU

/-- For a Hausdorff totally separated space whose hyperspace of nonempty closed
sets has a continuous selection, the three properties are equivalent. -/
theorem selection_tfae (X : Type*) [TopologicalSpace X] [T2Space X] [TotallySeparatedSpace X]
    (h : HasSelection (closedFamily X)) :
    [Dense (selectionValues X),
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V ⊆ U, IsClopen V ∧ V.Nonempty,
      QuasiRegular X].TFAE := by
  tfae_have 1 → 2 := clopen_pi_base_of_dense_selectionValues X
  tfae_have 2 → 3 := by
    intro hb U hU hUn
    obtain ⟨V, hVU, hV, hVn⟩ := hb U hU hUn
    exact ⟨V, hV.isOpen, hVn, hV.isClosed.closure_eq.symm ▸ hVU⟩
  tfae_have 3 → 1 := fun hq => dense_selectionValues_of_quasiRegular X hq h
  tfae_finish

/-! ## Axioms -/

#print axioms clopen_pi_base_of_quasiRegular
#print axioms dense_selectionValues_of_quasiRegular
#print axioms quasiRegular_of_regularSpace
#print axioms clopen_pi_base_of_regularSpace
#print axioms dense_selectionValues_of_regularSpace
#print axioms clopen_pi_base_of_metrizableSpace
#print axioms dense_selectionValues_of_metrizableSpace
#print axioms clopen_pi_base_of_dense_selectionValues
#print axioms selection_tfae
