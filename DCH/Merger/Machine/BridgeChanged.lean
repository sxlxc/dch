module

public import DCH.Merger.Machine.BridgeLocality
public import DCH.Merger.DepartureCredit

/-! For every mixed edge that can change the public predecessor, the
ordinary-arc charge reduces to an old bridge incident to the removed
point. A surviving old edge cannot be the searched edge in this interval. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set
open scoped Classical

def editedEnds (I J : Inputs) (post : List Point) := I.report J++post.head?.toList

theorem window_edge_new {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    {l r : Point} (edge : Adjacent (upperVertices (I.replace d p L).points) l r)
    (target : r∈editedEnds I (I.replace d p L) post) :
    ¬Adjacent (upperVertices I.points) l r := by
  intro old
  rcases List.mem_append.mp target with new_|guard_
  · exact of_decide_eq_true (List.mem_filter.mp new_).2 (mem_upperChain.mpr old.2.1)
  · have right : post.head?=some r := Option.mem_toList.mp guard_
    obtain ⟨rest,eq⟩ := List.head?_eq_some_iff.mp right
    rw [eq] at cut
    have ord := upperChain_increasing I.points
    change I.visible.Pairwise _ at ord
    rw [cut,List.pairwise_append] at ord
    obtain ⟨_,after,before⟩ := ord
    have pr := (List.pairwise_cons.mp after).1 r List.mem_cons_self
    have oldL : l∈I.visible := mem_upperChain.mpr old.1
    rw [cut,List.mem_append] at oldL
    rcases oldL with lo|tail
    · exact pr.not_ge (old.2.2.2 p (mem_upperChain.mp legal.exposed) (before l lo p List.mem_cons_self))
    · rcases List.mem_cons.mp tail with lost|other
      · have member := upperVertices_subset _ edge.1;exact gone ((congrArg (fun q => q∈(I.replace d p L).points) lost).mp member)
      · rcases List.mem_cons.mp other with same|m
        · exact edge.2.2.1.ne (congrArg Prod.fst same)
        · exact edge.2.2.1.asymm ((List.pairwise_cons.mp (List.pairwise_cons.mp after).2).1 l m)

theorem side_union (I : Inputs) (g : Bool) : (I.side g).toFinset∪(I.side (!g)).toFinset=I.points := by
  cases g <;> simp [Inputs.side,Inputs.points,Finset.union_comm]

theorem local_ordinary_charge {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post) (before : GeneralPosition I.points)
    (g : Bool) (oldSel newSel : Finset Point) (csp : ℕ) {z l r : Point}
    (pv : z∈upperVertices (I.side g).toFinset) (distinct : z∉I.side (!g)) (still : z∈(I.replace d p L).side g)
    (outer : z∉upperClosure ((I.replace d p L).side (!g)).toFinset)
    (edge : Adjacent (upperVertices (I.replace d p L).points) l r) (target : r∈editedEnds I (I.replace d p L) post)
    (under : z.1∈Ioo l.1 r.1) :
    let J := I.replace d p L
    (phase (J.side g).toFinset (J.side (!g)).toFinset newSel z).credit csp+1 ≤
      (phase (I.side g).toFinset (I.side (!g)).toFinset oldSel z).credit csp ∨
    (z∉upperClosure (I.side (!g)).toFinset ∧ ∃ x y : Point,Adjacent (upperVertices I.points) x y ∧
      z.1∈Ioo x.1 y.1 ∧ Overlay.Mixed (I.side g).toFinset (I.side (!g)).toFinset x y ∧ (x=p ∨ y=p)) := by
  let J := I.replace d p L
  have c := ordinary_arc_charge oldSel newSel csp (side_union I g ▸ before) pv
    (fun m => distinct (List.mem_toFinset.mp m)) (List.mem_toFinset.mpr still) outer
    (show upperClosure ((J.side g).toFinset∪(J.side (!g)).toFinset : Finset Point) ⊆ _ by rw [side_union,side_union];exact legal.union_shrinks)
    (side_union J g ▸ edge) under
  rcases c with paid|⟨out,x,y,old,within,mixed,damage⟩
  · exact .inl paid
  · rw [side_union] at old damage
    refine .inr ⟨out,x,y,old,within,mixed,?_⟩
    rcases damage with lost|lost|same
    · exact .inl (by_contra (fun ne => lost (retains_input (upperVertices_subset _ old.1) ne)))
    · exact .inr (by_contra (fun ne => lost (retains_input (upperVertices_subset _ old.2.1) ne)))
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact (window_edge_new legal gone cut edge target old).elim

end DCH.Merger.Physical.BridgeCode
