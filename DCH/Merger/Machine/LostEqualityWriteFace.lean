module

public import DCH.Merger.Machine.LostEqualityAcquire

/-! Build a replacement directional face from the current four
support pointers. A surviving event's old public payload may already
contain bridge links, so these inputs come directly from the scan. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open BridgeCode.Capture
open CertificateDifference (Column Proposal)
open scoped Classical

def Support.faceArgs (x : Support) (o : OwnerPair) (side : Bool) (s : Mem) :=
  let first := if side then x.c else x.a
  let last := if side then x.d else x.b
  let a := ((s.put 72 (.ptr (o.cell side))).put 73 (.ptr o.publicId)).put 74 (.scalar x.num)
  ((a.put 75 (.scalar x.den)).put 76 (.ptr first)).put 77 (.ptr last)

def writeFace : Routine R F := .seq 5 (allocate 78) (fillFace.code 5)
def faceCost := 6+1+(1+fillFace.cost+1)+1

def Support.Snap (x : Support) (o : OwnerPair) (side : Bool) (s t : Mem) (j : ℕ) :=
  writeFace.Runs (x.faceArgs o side s) t (1+fillFace.cost+1) (s.size+1) ∧ t.reg 78=.ptr j

structure FaceFor (h : Storage) (o : OwnerPair) (side : Bool) (p : Proposal) (col : ℝ) (face : EndRow) : Prop where
  edge : face.edge=some (proposalFace p side)
  column : face.column=col
  stored : face.Stored h
  back : read h face.addr 3=some (.ptr o.publicId)
  guard : read h face.addr 8=some (.ptr (o.cell side))

theorem FaceFor.allocated {h k : Storage} {ids o d p c v} (f : FaceFor h o d p c v) (al : Allocated h k ids) :
    FaceFor k o d p c v :=
  ⟨f.edge,f.column,EndRow.allocated al f.stored,allocated_read al f.back,allocated_read al f.guard⟩

theorem write_face (s : Mem) (o : OwnerPair) (side : Bool) {p : Proposal} {col : ℝ}
    (hit : p.edges.Meets col) :
    ∃t face,(supportOf p).Snap o side s t face.addr ∧ Allocated s.heap t.heap [face.addr] ∧
      FaceFor t.heap o side p col face := by
  obtain ⟨pos,eq⟩ := p.edges.homogeneous hit
  let v := (supportOf p).faceArgs o side s
  let i := fresh v
  let u := allocation v 78
  let edge := proposalFace p side
  let face : EndRow := ⟨i,col,some edge⟩
  let data := faceData (.scalar p.edges.num) (.scalar p.edges.denom)
    (.ptr edge.1.addr) (.ptr edge.2.addr) (.ptr o.publicId) (.ptr (o.cell side))
  let t : Mem := ⟨u.reg,s.heap.insert i data⟩
  have write : fillFace.exec u=some t := by
    cases side <;> simp [fillFace,ops,Script.exec,Atom.exec,u,allocation,t,data,faceData,
      v,Support.faceArgs,Store.put,i,edge,proposalFace,supportOf,Shells.support,shells]
  have run := Routine.seq_runs 5 (allocate_runs v 78) (fillFace.sound 5 write).1
  have sz : u.size=s.size+1 := by
    change (v.heap.insert i _).keys.card=s.heap.keys.card+1
    rw [insertKeys,Finset.card_insert_of_notMem (fresh_unused v)];rfl
  have rd (j) : read t.heap face.addr j=some (data j) := by simp [t,face,FingerTree.Code.read]
  refine ⟨t,face,⟨run.mono (by omega) (by change max (s.size+1) u.size≤_;rw [sz];omega),rfl⟩,
    .push .nil _ _ (fresh_unused v),rfl,rfl,⟨⟨p.edges.denom,pos,?_,rd 7⟩,?_⟩,rd 3,rd 8⟩
  · change read t.heap face.addr 0=some (.scalar (col*p.edges.denom))
    rw [←eq]
    exact rd 0
  · intro d
    cases d
    · exact rd 5
    · exact rd 6

end DCH.Merger.Physical.PaperReplace.EqualityIndex
