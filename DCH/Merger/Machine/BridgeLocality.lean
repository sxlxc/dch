module

public import DCH.Merger.Machine.BridgeMark

/-! Outside the replaced public interval every incoming mixed bridge
is unchanged. On a disjoint two-source update the only required mixed
writes lie on the newly exposed rows or at the surviving right guard. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def exclusive (I : Inputs) := Disjoint I.left.toFinset I.right.toFinset

theorem retainedSide {I : Inputs} {d p L q} (old : q∈I.points) (different : q≠p) (after : exclusive (I.replace d p L)) (g : Bool) :
    q∈(I.replace d p L).side g ↔ q∈I.side g := by
  have keep (g : Bool) (m : q∈I.side g) : q∈(I.replace d p L).side g := by
    cases d <;> cases g <;> first | exact m | exact mem_splice_of_ne m different
  refine ⟨?_,keep g⟩
  intro m
  by_contra absent
  have opp : q∈I.side (!g) := by
    cases g
    · exact List.mem_toFinset.mp ((Finset.mem_union.mp old).resolve_left (fun m => absent (List.mem_toFinset.mp m)))
    · exact List.mem_toFinset.mp ((Finset.mem_union.mp old).resolve_right (fun m => absent (List.mem_toFinset.mp m)))
  have both := keep (!g) opp
  cases g
  · exact Finset.disjoint_left.mp after (List.mem_toFinset.mpr m) (List.mem_toFinset.mpr both)
  · exact Finset.disjoint_left.mp after (List.mem_toFinset.mpr both) (List.mem_toFinset.mpr m)

theorem retainedMixed {I : Inputs} {d p L prev q} (oldQ : q∈I.points) (oldP : ∀ a∈prev,a∈I.points)
    (neQ : q≠p) (neP : ∀ a∈prev,a≠p) (after : exclusive (I.replace d p L)) :
    mixed (I.replace d p L) prev q=mixed I prev q := by
  have same : q∈(I.replace d p L).left ↔ q∈I.left := retainedSide oldQ neQ after false
  have choice : chooseSide (I.replace d p L) q=chooseSide I q := by simp [chooseSide,same]
  cases prev with
  | none => rfl
  | some a => simp [mixed,choice,retainedSide (oldP a rfl) (neP a rfl) after]

theorem prev_iff {I : Inputs} {pre post p q} (cut : I.visible=pre++q::post) :
    pre.getLast?=some p ↔ Adjacent (upperVertices I.points) p q := by
  have before := Publish.previous_of_cut cut
  exact ⟨fun eq => by rw [eq] at before;exact before,fun edge => Publish.previous_unique upperVertex_x_injective before
    (show Publish.Previous _ q (some p) from edge)⟩

theorem incoming_iff {I : Inputs} {h loc} : Incoming h I loc ↔
    ∀ pre post q,I.visible=pre++q::post → read h (loc q) 5=some (Publish.encode loc (mixed I pre.getLast? q)) := by
  constructor
  · intro links pre post q cut
    obtain ⟨val,rd,valid⟩ := links q (cut ▸ List.mem_append_right _ List.mem_cons_self)
    have same : val=mixed I pre.getLast? q := by
      apply Option.ext
      intro x
      rw [valid,mixed_iff,prev_iff cut]
    exact same ▸ rd
  · intro rows q hq
    obtain ⟨pre,post,cut⟩ := List.append_of_mem hq
    exact ⟨_,rows pre post q cut,fun x => by rw [mixed_iff,prev_iff cut]⟩

/-- A vertex strictly before the splice, or strictly after its first
right guard, retains its actual predecessor, including a missing left end. -/
theorem outside_cuts {α : Type} {pre fresh post : List α} {p q : α} (member : q∈pre++fresh++post)
    (outside : q∉fresh++post.head?.toList) :
    ∃ a b c e : List α,pre++p::post=a++q::b ∧ pre++fresh++post=c++q::e ∧ a.getLast?=c.getLast? := by
  rw [List.mem_append,List.mem_append] at member
  rcases member with (bef|new_)|aft
  · obtain ⟨x,y,cut⟩ := List.append_of_mem bef
    exact ⟨x,y++p::post,x,y++fresh++post,by simp [cut],by simp [cut],rfl⟩
  · exact (outside (List.mem_append_left _ new_)).elim
  · cases post with
    | nil => contradiction
    | cons b bs =>
      have later : q∈bs := (List.mem_cons.mp aft).resolve_left (fun eq => outside (by simp [eq]))
      obtain ⟨u,v,eq⟩ := List.append_of_mem later
      exact ⟨pre++p::b::u,v,(pre++fresh)++b::u,v,by simp [eq],by simp [eq,List.append_assoc],
        by rw [show pre++p::b::u=(pre++[p])++b::u by simp,List.getLast?_append_of_ne_nil _ (by simp : b::u≠[]),List.getLast?_append_of_ne_nil _ (by simp : b::u≠[])]⟩

theorem retained_incoming {I d p L pre post h loc} (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post) (after : exclusive (I.replace d p L))
    (old : Incoming h I loc) {q} (member : q∈(I.replace d p L).visible)
    (outside : q∉I.report (I.replace d p L)++post.head?.toList) :
    ∃ val,read h (loc q) 5=some (Publish.encode loc val) ∧
      ∀ x,val=some x ↔ Adjacent (upperVertices (I.replace d p L).points) x q ∧ x∉(I.replace d p L).side (chooseSide (I.replace d p L) q) := by
  let J := I.replace d p L
  let fresh := I.report J
  have now : J.visible=pre++fresh++post := JoinDelete.chain_splice gone legal.union_shrinks
    (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) cut
  obtain ⟨a,b,c,e,former,present,eq⟩ := outside_cuts (p:=p) (now ▸ member) outside
  have oldCut := cut.trans former
  have newCut := now.trans present
  let prev := a.getLast?
  have ob (x) (m : x∈a++[q]) : x∈I.points := upperVertices_subset _ (mem_upperChain.mp (show x∈I.visible by rw [oldCut];simpa [List.append_assoc] using List.mem_append_left b m))
  have nb (x) (m : x∈c++[q]) : x∈J.points := upperVertices_subset _ (mem_upperChain.mp (show x∈J.visible by rw [newCut];simpa [List.append_assoc] using List.mem_append_left e m))
  have diff (x) (m : x∈c++[q]) : x≠p := fun k => gone (show p∈J.points by rw [←k];exact nb x m)
  have stable := retainedMixed (prev:=prev) (ob q (by simp))
    (fun x hx => ob x (List.mem_append_left _ (List.mem_of_mem_getLast? hx))) (diff q (by simp))
    (fun x hx => diff x (List.mem_append_left _ (List.mem_of_mem_getLast? (eq ▸ hx)))) after
  refine ⟨mixed J c.getLast? q,?_,fun x => by rw [mixed_iff,prev_iff newCut]⟩
  rw [←eq,show mixed J a.getLast? q=mixed I a.getLast? q from stable]
  exact incoming_iff.mp old a b q oldCut

end DCH.Merger.Physical.BridgeCode
