module

public import DCH.Merger.Machine.LostEqualityFacing
public import DCH.Merger.Machine.LostEqualityEmit

/-! Snapshot a facing edge into a fresh directional record. The old
archive can still retire its own edge even when a surviving crossing's
new supporting segment differs. The snapshot points back to the stable
directional guard and to the shared public event. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice BridgeCode Publish
open CertificateDifference (Proposal Column)
open scoped Classical

def opposingFirst (d : Bool) : Fin F := if d then 5 else 2
def opposingLast (d : Bool) : Fin F := if d then 6 else 3
def proposalFace (p : Proposal) (d : Bool) := if d then (p.c,p.d) else (p.a,p.b)
def readFace (d : Bool) : Code := .seq (load 73 0 74) (.seq (load 73 7 75)
  (.seq (load 73 (opposingFirst d) 76) (load 73 (opposingLast d) 77)))
def fillFace : Code := ops [.write 78 0 74,.write 78 7 75,.write 78 5 76,.write 78 6 77,.write 78 3 73,.write 78 8 72]
def snapshot (d : Bool) : Routine R F := .seq 5 ((readFace d).code 5) (.seq 5 (allocate 78) (fillFace.code 5))

def faceData (num den first last publicId guard : Word) : Fin 9→Word :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (fun _ => .nil) 0 num) 7 den) 5 first) 6 last) 3 publicId) 8 guard

theorem snapshot_face (s : Mem) (d : Bool) (p : Proposal) (x : ℝ) (guard : ℕ) (cert : p.Stored s.heap)
    (col : Column s.heap (p.row,x)) (event : s.reg 73=.ptr p.row) (owner : s.reg 72=.ptr guard) :
    ∃ (t : Mem) (face : EndRow), (snapshot d).Runs s t 22 (s.size+1) ∧ Allocated s.heap t.heap [face.addr] ∧
      face.edge=some (proposalFace p d) ∧ face.column=x ∧ face.Stored t.heap ∧
      read t.heap face.addr 3=some (.ptr p.row) ∧ read t.heap face.addr 8=some (.ptr guard) ∧ t.reg 78=.ptr face.addr ∧
      ∀j : Reg,j∉[74,75,76,77,78] → t.reg j=s.reg j := by
  obtain ⟨den,pos,num,denom⟩ := col
  let ed := proposalFace p d
  let a := s.put 74 (.scalar (x*den))
  let b := a.put 75 (.scalar den)
  let c := b.put 76 (.ptr ed.1.addr)
  let v := c.put 77 (.ptr ed.2.addr)
  have l : read s.heap p.row (opposingFirst d)=some (.ptr ed.1.addr) := by cases d <;> first | exact cert.a | exact cert.c
  have r : read s.heap p.row (opposingLast d)=some (.ptr ed.2.addr) := by cases d <;> first | exact cert.b | exact cert.d
  have ae : (load 73 0 74 : Code).exec s=some a := read_exec event num
  have be : (load 73 7 75 : Code).exec a=some b := read_exec event denom
  have ce : (load 73 (opposingFirst d) 76 : Code).exec b=some c := read_exec event l
  have ve : (load 73 (opposingLast d) 77 : Code).exec c=some v := read_exec event r
  have reads : (readFace d).exec s=some v := by simp only [readFace,Script.exec,ae,be,ce,ve,Option.bind_some]
  let i := fresh v
  let u := allocation v 78
  let face : EndRow := ⟨i,x,some ed⟩
  let t : Mem := ⟨u.reg,s.heap.insert i (faceData (.scalar (x*den)) (.scalar den) (.ptr ed.1.addr) (.ptr ed.2.addr) (.ptr p.row) (.ptr guard))⟩
  have write : fillFace.exec u=some t := by
    simp [fillFace,ops,Script.exec,Atom.exec,u,allocation,t,faceData,v,c,b,a,Store.put,i,event,owner]
  have call := Routine.seq_runs 5 ((readFace d).sound 5 reads).1 (Routine.seq_runs 5 (allocate_runs v 78) (fillFace.sound 5 write).1)
  have sz : u.size=s.size+1 := by
    change (v.heap.insert i _).keys.card=s.heap.keys.card+1
    rw [insertKeys,Finset.card_insert_of_notMem (fresh_unused v)];rfl
  refine ⟨t,face,call.mono (by cases d <;> decide) (by change max s.size (max (s.size+1) u.size)≤_;rw [sz];omega),
    .push .nil _ _ (fresh_unused v),rfl,rfl,⟨⟨den,pos,?_,?_⟩,?_⟩,?_,?_,rfl,?_⟩
  · simp [t,face,FingerTree.Code.read,faceData]
  · simp [t,face,FingerTree.Code.read,faceData]
  · intro right
    cases right <;> simp [t,face,FingerTree.Code.read,faceData,shellField,EndRow.inside,word]
  · simp [t,face,FingerTree.Code.read,faceData]
  · simp [t,face,FingerTree.Code.read,faceData]
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    simp [t,u,allocation,v,c,b,a,Store.put,ne]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
