module

public import DCH.JoinDelete.Deletion
public import DCH.Merger.Boundary
public import DCH.Merger.Report
import Mathlib.Tactic

/-! Bottom-up propagation of a visible deletion in §3.2. The vertices
exposed after removing an input form exactly the contiguous replacement
run required by a parent merger. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Merger Set

private theorem order_around {A B S : List Point} {p q : Point}
    (inc : S.Pairwise (fun a b => a.1 < b.1)) (hs : S = A ++ p::B)
    (hq : q ∈ S) :
    (q.1 < p.1 ↔ q ∈ A) ∧ (p.1 < q.1 ↔ q ∈ B) := by
  subst S
  obtain ⟨_,hB,ab⟩ := List.pairwise_append.mp inc
  obtain ⟨after,_⟩ := List.pairwise_cons.mp hB
  have before : ∀ a ∈ A, a.1 < p.1 := fun a ha => ab a ha p (by simp)
  rcases List.mem_append.mp hq with ha | hb
  · have small := before q ha
    exact ⟨iff_of_true small ha,iff_of_false small.asymm (fun h => small.asymm (after q h))⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨iff_of_false (lt_irrefl _) (fun h => (before q h).false),
        iff_of_false (lt_irrefl _) (fun h => (after q h).false)⟩
    · have big := after q hb
      exact ⟨iff_of_false big.asymm (fun h => big.asymm (before q h)),iff_of_true big hb⟩

/-- The survivor immediately to the right of a newly visible point, if
there is a survivor on the left-to-right prefix ending before p, would
contradict persistence of an old edge. The symmetric argument is packaged
together using the two nearest old vertices bracketing the query. -/
private theorem between_old_neighbors {S T : Finset Point} {p q : Point}
    (shrink : upperClosure T ⊆ upperClosure S) (keep : ∀ a ∈ vertexFinset S, a ≠ p → a ∈ T)
    (newPoint : q ∈ vertexFinset T) (fresh : q ∉ vertexFinset S) :
    (∀ a ∈ vertexFinset S, a.1 < p.1 → a.1 < q.1) ∧
    (∀ a ∈ vertexFinset S, p.1 < a.1 → q.1 < a.1) := by
  let V := vertexFinset S
  have hq := mem_vertexFinset.mp newPoint
  have oldSpan := (Overlay.closure_iff_roof.mp (shrink hq.1)).1
  have noColumn (a : Point) (ha : a ∈ V) (ne : a ≠ p) : a.1 ≠ q.1 := by
    intro eq
    have av := upperVertex_persists shrink (mem_vertexFinset.mp ha) (keep a ha ne)
    exact fresh ((upperVertex_x_injective av hq eq) ▸ ha)
  obtain ⟨⟨left,hl,h₁⟩,⟨right,hr,h₂⟩⟩ := oldSpan
  obtain ⟨l,hL,largest⟩ := (V.filter (fun a => a.1 ≤ q.1)).exists_max_image Prod.fst
    ⟨left,Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (mem_upperChain.mp hl),h₁⟩⟩
  obtain ⟨r,hR,smallest⟩ := (V.filter (fun a => q.1 ≤ a.1)).exists_min_image Prod.fst
    ⟨right,Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (mem_upperChain.mp hr),h₂⟩⟩
  obtain ⟨hlV,hlq⟩ := Finset.mem_filter.mp hL
  obtain ⟨hrV,hqr⟩ := Finset.mem_filter.mp hR
  have incident : l = p ∨ r = p := by
    by_contra! away
    have hlq' := lt_of_le_of_ne hlq (noColumn l hlV away.1)
    have hqr' := lt_of_le_of_ne hqr (noColumn r hrV away.2).symm
    have adj : Adjacent (upperVertices S) l r := by
      refine ⟨mem_vertexFinset.mp hlV,mem_vertexFinset.mp hrV,hlq'.trans hqr',?_⟩
      intro v hv hlt
      have hv' := mem_vertexFinset.mpr hv
      by_cases hx : v.1 ≤ q.1
      · exact (hlt.not_ge (largest _ (Finset.mem_filter.mpr ⟨hv',hx⟩))).elim
      · exact smallest _ (Finset.mem_filter.mpr ⟨hv',(le_of_not_ge hx)⟩)
    have stays := adjacent_persists adj shrink (keep l hlV away.1) (keep r hrV away.2)
    exact hqr'.not_ge (stays.2.2.2 q hq hlq')
  constructor
  · intro a ha hap
    by_contra! hqa
    have hne : a ≠ p := fun e => hap.ne (congrArg Prod.fst e)
    have strict := lt_of_le_of_ne hqa (noColumn a ha hne).symm
    have bound := smallest a (Finset.mem_filter.mpr ⟨ha,hqa⟩)
    rcases incident with rfl | rfl <;> linarith
  · intro a ha hpa
    by_contra! haq
    have hne : a ≠ p := fun e => hpa.ne (congrArg Prod.fst e.symm)
    have strict := lt_of_le_of_ne haq (noColumn a ha hne)
    have bound := largest a (Finset.mem_filter.mpr ⟨ha,haq⟩)
    rcases incident with rfl | rfl <;> linarith

/-- Exact splice into the old chain on a shrinking deletion. Every surviving
vertex remains in order and no scan of its unaffected prefix or suffix is
needed to specify the new parent replacement. -/
theorem chain_splice {S T : Finset Point} {p : Point} (absent : p ∉ T)
    (shrink : upperClosure T ⊆ upperClosure S)
    (keep : ∀ a ∈ vertexFinset S, a ≠ p → a ∈ T)
    {A B : List Point} (old : UpperChain S = A ++ p::B) :
    let fresh := (UpperChain T).filter fun a => decide (a ∉ UpperChain S)
    UpperChain T = A ++ fresh ++ B := by
  let fresh := (UpperChain T).filter fun a => decide (a ∉ UpperChain S)
  have inc := upperChain_increasing S
  have before a (ha : a ∈ A) : a ∈ vertexFinset S ∧ a.1 < p.1 := by
    have mem : a ∈ UpperChain S := old ▸ List.mem_append_left _ ha
    exact ⟨mem_vertexFinset.mpr (mem_upperChain.mp mem),((order_around inc old mem).1).mpr ha⟩
  have after a (ha : a ∈ B) : a ∈ vertexFinset S ∧ p.1 < a.1 := by
    have mem : a ∈ UpperChain S := old ▸ List.mem_append_right _ (List.mem_cons_of_mem _ ha)
    exact ⟨mem_vertexFinset.mpr (mem_upperChain.mp mem),((order_around inc old mem).2).mpr ha⟩
  have new_iff (a : Point) : a ∈ fresh ↔ a ∈ vertexFinset T ∧ a ∉ vertexFinset S := by
    simp [fresh]
  have horder a (ha : a ∈ fresh) := between_old_neighbors shrink keep ((new_iff a).mp ha).1 ((new_iff a).mp ha).2
  have incA := (List.pairwise_append.mp (old ▸ inc)).1
  have incB := (List.pairwise_cons.mp (List.pairwise_append.mp (old ▸ inc)).2.1).2
  have incNew := (upperChain_increasing T).filter fun a => decide (a ∉ UpperChain S)
  have sorted : (A++fresh++B).Pairwise (fun a b => a.1 < b.1) := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨incA,incNew,?_⟩,incB,?_⟩
    · intro a ha b hb
      exact (horder b hb).1 a (before a ha).1 (before a ha).2
    · intro a ha b hb
      rcases List.mem_append.mp ha with left | middle
      · exact (before a left).2.trans (after b hb).2
      · exact (horder a middle).2 b (after b hb).1 (after b hb).2
  have carry {a : Point} (h : a ∈ vertexFinset S) (hn : a ≠ p) : a ∈ UpperChain T :=
    mem_upperChain.mpr (upperVertex_persists shrink (mem_vertexFinset.mp h) (keep a h hn))
  have mem (a : Point) : a ∈ UpperChain T ↔ a ∈ A++fresh++B := by
    simp only [List.mem_append]
    constructor
    · intro ha
      by_cases ho : a ∈ UpperChain S
      · rw [old] at ho
        rcases List.mem_append.mp ho with aa | tail
        · exact .inl (.inl aa)
        · rcases List.mem_cons.mp tail with rfl | ab
          · exact (absent (upperVertices_subset _ (mem_upperChain.mp ha))).elim
          · exact .inr ab
      · exact .inl (.inr (List.mem_filter.mpr ⟨ha,by simp [ho]⟩))
    · rintro ((aa|an)|ab)
      · exact carry (before a aa).1 (fun h => (before a aa).2.ne (congrArg Prod.fst h))
      · exact (List.mem_filter.mp an).1
      · exact carry (after a ab).1 (fun h => (after a ab).2.ne (congrArg Prod.fst h.symm))
  have nd {L : List Point} (s : L.Pairwise (fun a b => a.1 < b.1)) : L.Nodup :=
    s.imp fun h e => h.ne (congrArg Prod.fst e)
  exact ((List.perm_ext_iff_of_nodup (nd (upperChain_increasing T)) (nd sorted)).mpr mem).eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ => (h₁.asymm h₂).elim) (upperChain_increasing T) sorted

/-- Replacing a physical child by its vertex list leaves the parent's closure
unchanged. This permits a parent merger to store only child outputs. -/
theorem child_hulls (S T : Finset Point) :
    UpperChain (vertexFinset S ∪ vertexFinset T) = UpperChain (S ∪ T) := by
  have cls (U : Finset Point) : upperClosure (vertexFinset U) = upperClosure U := by
    have he : (↑(vertexFinset U) : Set Point) = upperVertices U := by ext; simp
    rw [he,upperClosure_upperVertices]
  have eq : upperClosure (vertexFinset S ∪ vertexFinset T : Finset Point) = upperClosure (S ∪ T : Finset Point) :=
    (upperClosure_union_mono (cls S).le (cls T).le).antisymm (upperClosure_union_mono (cls S).ge (cls T).ge)
  have hv : vertexFinset (vertexFinset S ∪ vertexFinset T) = vertexFinset (S ∪ T) := by
    ext x
    simp only [mem_vertexFinset,upperVertices,eq]
  unfold UpperChain
  rw [hv]

@[simp] theorem upperChain_toFinset (S : Finset Point) : (UpperChain S).toFinset = vertexFinset S := by
  ext a
  simp

@[simp] theorem upperChain_vertices (S : Finset Point) : UpperChain (vertexFinset S) = UpperChain S := by
  have he : (↑(vertexFinset S) : Set Point) = upperVertices S := by ext; simp
  have hv : vertexFinset (vertexFinset S) = vertexFinset S := by
    ext p
    simp only [mem_vertexFinset,he,upperVertices]
    rw [show upperClosure ((upperClosure S).extremePoints ℝ) = upperClosure S from upperClosure_upperVertices S]
  unfold UpperChain
  rw [hv]

private theorem splice_cut {A B L : List Point} {p : Point} (hp : p ∉ A) :
    splice p L (A ++ p::B) = A ++ L ++ B := by
  induction A with
  | nil => simp [splice]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ : p ≠ x ∧ p ∉ xs := by simpa using hp
    simp [splice,Ne.symm hx,ih hn]

/-- Parent merger call generated by a child deletion. Its legality follows
from child geometry, shrinkage and survival of the old vertices. -/
theorem parent_call {S T R : Finset Point} {p : Point} (hit : p ∈ UpperChain (S ∪ R))
    (stored : p ∈ S) (absent : p ∉ T) (shrink : upperClosure T ⊆ upperClosure S)
    (keep : ∀ a ∈ vertexFinset S, a ≠ p → a ∈ T) :
    let I : Inputs := ⟨UpperChain S,UpperChain R⟩
    let L := (UpperChain T).filter fun a => decide (a ∉ UpperChain S)
    LegalReplace I false p L ∧ I.replace false p L = ⟨UpperChain T,UpperChain R⟩ ∧
      (I.replace false p L).visible = UpperChain (T ∪ R) := by
  let I : Inputs := ⟨UpperChain S,UpperChain R⟩
  let L := (UpperChain T).filter fun a => decide (a ∉ UpperChain S)
  have hp : p ∈ UpperChain S := mem_upperChain.mpr (mem_vertexFinset.mp
    (visible_in_child Finset.subset_union_left stored (mem_vertexFinset.mpr (mem_upperChain.mp hit))))
  obtain ⟨A,B,old⟩ := List.append_of_mem hp
  have sorted := upperChain_increasing S
  rw [old] at sorted
  have unique : p ∉ A := fun h => ((List.pairwise_append.mp sorted).2.2 _ h p (by simp)).false
  have out := chain_splice absent shrink keep old
  have replace : I.replace false p L = ⟨UpperChain T,UpperChain R⟩ := by
    change Inputs.mk (splice p L (UpperChain S)) _ = _
    rw [old,splice_cut unique]
    exact congrArg (fun l => Inputs.mk l (UpperChain R)) out.symm
  have cls (U : Finset Point) : upperClosure (vertexFinset U) = upperClosure U := by
    have he : (↑(vertexFinset U) : Set Point) = upperVertices U := by ext; simp
    rw [he,upperClosure_upperVertices]
  refine ⟨⟨hp,?_,?_,?_⟩,replace,?_⟩
  · simpa [I,Inputs.visible,Inputs.points,child_hulls] using hit
  · change (I.replace false p L).Legal
    rw [replace]
    simp [Inputs.Legal]
  · change upperClosure ((I.replace false p L).side false).toFinset ⊆ _
    rw [replace]
    simpa [Inputs.side,I,cls] using shrink
  · change (I.replace false p L).visible = _
    rw [replace]
    simp [Inputs.visible,Inputs.points,child_hulls]

end DCH.JoinDelete
