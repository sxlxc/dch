module

public import DCH.Merger.Machine.BridgeRouting

/-! Decode the source predecessor from the actual public two-source
representation, including a handle that owns an occurrence on both chains. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation Alignment
open scoped Classical

theorem ReadySource {m I dir l r A B es} (s : Creation.Ready m I dir l r A B es) {p} (mem : p∈I.visible) :
    Nonempty (SourcePred m.heap I (locate es) p) := by
  let d := chooseSide I p
  have input : p∈I.side d := by
    have h : p∈I.left.toFinset∪I.right.toFinset := upperVertices_subset _ (mem_upperChain.mp mem)
    by_cases left : p∈I.left
    · simp [d,chooseSide,Inputs.side,left]
    · simpa [d,chooseSide,Inputs.side,left] using List.mem_toFinset.mp ((Finset.mem_union.mp h).resolve_left (by simpa using left))
  let field := if d then B else A
  have pts : field.map Cell.point=I.side d := by cases e : d <;> simp [field,e,Inputs.side,s.left,s.right]
  have root : Thread m.heap (if d then r else l) field := by
    cases e : d with
    | false => simpa [field,e] using s.roots.leftSource
    | true => simpa [field,e] using s.roots.rightSource
  obtain ⟨v,hv,rfl⟩ := s.find input
  obtain ⟨item,hi,owns,pt,addr⟩ := s.members hv
  obtain ⟨base,valid⟩ := (s.refs item hi).1
  obtain ⟨pre,post,cut⟩ := List.append_of_mem hv
  have cut' : field=pre++v::post := cut
  have links := Position.fromThread (cut' ▸ root)
  have src : I.side d=pre.map Cell.point++v.point::post.map Cell.point := by simp [←pts,cut']
  have canonical : UpperChain (I.side d).toFinset=pre.map Cell.point++v.point::post.map Cell.point := (s.legal.side_canonical d).symm.trans src
  refine ⟨⟨v,pre.getLast?,input,?_,links.before,?_,?_⟩⟩
  · change if d then _ else _
    have owned := valid.shell d
    rw [owns] at owned
    have leftNone (D : d=true) : item.group.owners.atSide false=none := by
      cases has : item.group.owners.atSide false with
      | none => rfl
      | some c =>
        have member : c∈A := by have cutL : es.filterMap (fun e => e.group.owners.atSide false)=A := s.side false;rw [←cutL];exact List.mem_filterMap.mpr ⟨item,hi,has⟩
        have eq := (valid.rows false c has).1.trans pt.symm
        have left : v.point∈I.left := eq ▸ s.left ▸ List.mem_map_of_mem (f:=Cell.point) member
        simp [d,chooseSide,left] at D
    cases D : d
    · simpa [SharedHandle.side,D,ptr,addr] using owned
    · refine ⟨?_,?_⟩
      · simpa [SharedHandle.side,leftNone D,ptr,addr] using valid.shell false
      · simpa [SharedHandle.side,D,ptr,addr] using owned
  · intro q hq
    have hm : q∈field := cut' ▸ List.mem_append_left _ (List.mem_of_mem_getLast? hq)
    obtain ⟨j,hj,oc,_,where_⟩ := s.members hm
    rw [where_]
    exact (s.refs j hj).2.1 d q oc
  · simpa only [List.getLast?_map] using Publish.previous_of_cut canonical

end DCH.Merger.Physical.BridgeCode
