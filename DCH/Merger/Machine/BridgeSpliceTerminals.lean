module

public import DCH.Merger.Machine.ReplaceAllocatedScene
public import DCH.Merger.Machine.BridgeGapTransaction
public import DCH.Merger.Machine.BridgePublicationFrame

/-! Surviving bridge contacts still name the same source shells after
the physical splice. Recover their exact terminal addresses in the two
current threads from the stored old incidences. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture Overlay
open scoped Classical

variable {was : Storage} {t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}

theorem SplicePost.keep_shell (post : SplicePost was t I d p L dir l r A B es xs slots)
    {g c} (m : c∈cells g A B) (away : c.point≠p) : c∈post.chain g := by
  by_cases eq : g=d
  · subst g
    rw [post.guards.source] at m
    simp only [SplicePost.chain,patched,ite_true,List.mem_append]
    rcases List.mem_append.mp m with pre|rest
    · exact .inl (.inl pre)
    · rcases List.mem_cons.mp rest with rfl|after_
      · exact (away post.guards.point).elim
      · exact .inr after_
  · simpa [SplicePost.chain,patched,eq] using m

theorem SplicePost.surviving_terminals (post : SplicePost was t I d p L dir l r A B es xs slots)
    {room room' : Point→Bool→ℕ} {h : Storage} (atlas : Atlas I (fun g => cells g A B))
    (arcs : atlas.Stored was (locate es) room) (pts : ∀g,(cells g A B).map Cell.point=I.side g)
    (kept : ∀q∈(A++B).map Cell.point,∀f w,read was (room q f) 2=some w → read h (room' q f) 2=some w)
    (gone : p∉(I.replace d p L).points) (ex : exclusive (I.replace d p L))
    {g : Bool} {u v : Point} (prior : Adjacent (upperVertices I.points) u v) (mix : Mixed I.left.toFinset I.right.toFinset u v)
    (now : Adjacent (upperVertices (I.replace d p L).points) u v)
    (left : u∈((I.replace d p L).side g).toFinset) (right : v∈((I.replace d p L).side (!g)).toFinset) :
    ∃x∈post.chain g,∃y∈post.chain (!g),x.point=u ∧ y.point=v ∧
      read h (room' u true) 2=some (.ptr y.addr) ∧ read h (room' v false) 2=some (.ptr x.addr) := by
  let J := I.replace d p L
  have off {q : Point} (m : q∈upperVertices J.points) : q≠p := fun eq => gone ((congrArg (fun x => x∈J.points) eq).mp (upperVertices_subset _ m))
  have lu := ((retainedSide (p:=p) (upperVertices_subset _ prior.1) (off now.1) ex g).mp (List.mem_toFinset.mp left))
  have rv := ((retainedSide (p:=p) (upperVertices_subset _ prior.2.1) (off now.2.1) ex (!g)).mp (List.mem_toFinset.mp right))
  obtain ⟨a,ma,au⟩ := List.mem_map.mp ((pts g).symm ▸ lu)
  obtain ⟨b,mb,bv⟩ := List.mem_map.mp ((pts (!g)).symm ▸ rv)
  subst u v
  obtain ⟨out,fo,oy⟩ := atlas.covers g a ma true b.point (List.mem_toFinset.mpr rv) mix prior
  obtain ⟨inc,fi,ix⟩ := atlas.covers (!g) b mb false a.point (by simpa using List.mem_toFinset.mpr lu) mix prior
  have xm : inc.contact∈cells g A B := by simpa using (atlas.members (!g) b mb false inc fi).2.2
  have ym := (atlas.members g a ma true out fo).2.2
  refine ⟨inc.contact,post.keep_shell xm (ix ▸ off now.1),out.contact,post.keep_shell ym (oy ▸ off now.2.1),ix,oy,?_,?_⟩
  · exact kept _ (List.mem_map_of_mem (f:=Cell.point) (Retained.side_in ma)) true _ ((arcs.slots g a ma).used true out fo).target
  · exact kept _ (List.mem_map_of_mem (f:=Cell.point) (Retained.side_in mb)) false _ ((arcs.slots (!g) b mb).used false inc fi).target

end DCH.Merger.Physical.PaperReplace

namespace DCH.Merger.Physical.BridgeCode.GapBinding
open PointerMachine FingerTree.Code SourceSplice Capture

theorem Updated.resident {J h k loc room e g a b searched left right}
    (v : Updated J h k loc room e g a b searched left right)
    (old : searched=false → ∃x∈left,∃y∈right,x.point=e.1 ∧ y.point=e.2 ∧
      read h (room e.1 true) 2=some (.ptr y.addr) ∧ read h (room e.2 false) 2=some (.ptr x.addr)) :
    ∃x∈left,∃y∈right,x.point=e.1 ∧ y.point=e.2 ∧
      let out : Data := ⟨a,b,y⟩
      let inc : Data := ⟨b,a,x⟩
      out.Valid (J.side g).toFinset (J.side (!g)).toFinset e.1 true ∧ inc.Valid (J.side (!g)).toFinset (J.side g).toFinset e.2 false ∧
      (out.atRow (room e.1 true)).Stored k ∧ (inc.atRow (room e.2 false)).Stored k := by
  obtain ⟨u,w,pu,pw,va,vb,st,si,write⟩ := v.slots
  have actual : ∃x∈left,∃y∈right,x.point=e.1 ∧ y.point=e.2 ∧
      read k (room e.1 true) 2=some (.ptr y.addr) ∧ read k (room e.2 false) 2=some (.ptr x.addr) := by
    cases searched
    · obtain ⟨x,mx,y,my,px,py,rx,ry⟩ := old rfl
      have same (j) : read k j 2=read h j 2 := by
        rw [write];simp only [Bool.false_eq_true,ite_false,Data.reface]
        repeat' rw [CrossingRoute.outside_write (by rintro ⟨_,h⟩; norm_num at h)]
      exact ⟨x,mx,y,my,px,py,(same _).trans rx,(same _).trans ry⟩
    · exact v.terminals rfl
  obtain ⟨x,mx,y,my,px,py,rx,ry⟩ := actual
  have yy : y.point=w.point := py.trans pw.symm
  have xx : x.point=u.point := px.trans pu.symm
  exact ⟨x,mx,y,my,px,py,⟨yy ▸ va.contact,yy ▸ va.adjacent,yy ▸ va.event⟩,
    ⟨xx ▸ vb.contact,xx ▸ vb.adjacent,xx ▸ vb.event⟩,⟨st.edit,st.keep,rx⟩,⟨si.edit,si.keep,ry⟩⟩

end DCH.Merger.Physical.BridgeCode.GapBinding

namespace DCH.Merger.Physical.BridgeCode.CrossingRoute
open PointerMachine FingerTree.Code SourceSplice Capture

/-- The actual two source contacts in the final heap, for either a finite
crossing or a vertical ray. Searching produces their shell addresses;
refacing leaves the old contact pointers in the two rooms. -/
theorem Updated.resident {J h k loc room id z e g a b searched rev xs}
    (v : Updated J h k loc room id z e g a b searched rev xs)
    (old : searched=false → ∃x∈xs g,∃y∈xs (!g),x.point=e.1 ∧ y.point=e.2 ∧
      read h (room e.1 true) 2=some (.ptr y.addr) ∧ read h (room e.2 false) 2=some (.ptr x.addr)) :
    ∃x∈xs g,∃y∈xs (!g),x.point=e.1 ∧ y.point=e.2 ∧
      let out : Data := ⟨a,b,y⟩
      let inc : Data := ⟨b,a,x⟩
      out.Valid (J.side g).toFinset (J.side (!g)).toFinset e.1 true ∧ inc.Valid (J.side (!g)).toFinset (J.side g).toFinset e.2 false ∧
      (out.atRow (room e.1 true)).Stored k ∧ (inc.atRow (room e.2 false)).Stored k := by
  obtain ⟨u,w,pu,pw,va,vb,st,si,write⟩ := v.slots
  have actual : ∃x∈xs g,∃y∈xs (!g),x.point=e.1 ∧ y.point=e.2 ∧
      read k (room e.1 true) 2=some (.ptr y.addr) ∧ read k (room e.2 false) 2=some (.ptr x.addr) := by
    cases searched
    · obtain ⟨x,mx,y,my,px,py,rx,ry⟩ := old rfl
      obtain ⟨left,right⟩ := v.terminals.2 rfl
      have same (j) (away : j≠id) : read k j 2=read h j 2 := by
        rw [write];simp only [Bool.false_eq_true,ite_false,Retarget.labelHeap,Data.reface]
        repeat' rw [outside_write (by rintro ⟨eq,h⟩;first | exact away eq | norm_num at h)]
      exact ⟨x,mx,y,my,px,py,(same _ left).trans rx,(same _ right).trans ry⟩
    · exact v.terminals.1 rfl
  obtain ⟨x,mx,y,my,px,py,rx,ry⟩ := actual
  have yy : y.point=w.point := py.trans pw.symm
  have xx : x.point=u.point := px.trans pu.symm
  exact ⟨x,mx,y,my,px,py,⟨yy ▸ va.contact,yy ▸ va.adjacent,yy ▸ va.event⟩,
    ⟨xx ▸ vb.contact,xx ▸ vb.adjacent,xx ▸ vb.event⟩,⟨st.edit,st.keep,rx⟩,⟨si.edit,si.keep,ry⟩⟩

end DCH.Merger.Physical.BridgeCode.CrossingRoute
