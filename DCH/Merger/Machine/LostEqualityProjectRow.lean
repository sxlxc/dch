module

public import DCH.Merger.Machine.LostEqualityComparison

/-! Decode a temporary comparison occurrence into the public equality row
it names. The public queue preserves the occurrence order. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish
open CertificateDifference (Column)
open scoped Classical

def publicIds (ds : List ComparisonRow) := ds.map ComparisonRow.publicId
def scratchIds (ds : List ComparisonRow) := ds.map ComparisonRow.addr
def References (h : Storage) (ds : List ComparisonRow) :=
  ∀r∈ds,read h r.addr 2=some (.ptr r.publicId) ∧ Column h r.source

theorem ComparisonRows.references {h : Storage} {ds} (rows : ComparisonRows h ds) : References h ds := by
  induction ds with
  | nil => intro _ m;cases m
  | cons v vs ih =>
    intro r m
    rcases List.mem_cons.mp m with rfl|t
    · exact ⟨rows.2.2.1,rows.2.2.2.1⟩
    · exact ih rows.2.2.2.2 _ t

theorem References.kept {h k : Storage} {ds} (refs : References h ds)
    (keep : ∀i f,f≠1 → f≠4 → read k i f=read h i f) : References k ds := by
  intro r m
  obtain ⟨ref,den,pos,num,d⟩ := refs r m
  exact ⟨(keep _ 2 (by decide) (by decide)).trans ref,den,pos,
    (keep _ 0 (by decide) (by decide)).trans num,(keep _ 7 (by decide) (by decide)).trans d⟩

def dereference (dst : Reg) : Code :=
  .branch (.equal 80 5) (assign (.copy 5 dst)) (load 80 2 dst)

theorem dereference_exec (s : Mem) (dst : Reg) (ds : List ComparisonRow) (refs : References s.heap ds)
    (cursor : s.reg 80=nextAt (scratchIds ds) .nil) (nul : s.reg 5=.nil) :
    (dereference dst).exec s=some (s.put dst (nextAt (publicIds ds) .nil)) := by
  cases ds with
  | nil => simp [dereference,Script.exec,Comparison.target,cursor,scratchIds,publicIds,nextAt,nul,assign,Atom.exec,Assignment.eval]
  | cons v vs =>
    have cur : s.reg 80=.ptr v.addr := cursor
    have tst : (Comparison.equal (80 : Reg) 5).target s=some false := by simp [Comparison.target,cur,nul]
    simp only [dereference,Script.exec,tst]
    exact read_exec cur (refs v List.mem_cons_self).1

def projectRow : Code := .seq (load 80 2 82) (.seq (load 80 4 80) (.seq (dereference 84)
  (.seq (putField 82 1 84) (putField 82 4 84))))

theorem project_row (s : Mem) (v : ComparisonRow) (ds : List ComparisonRow) (refs : References s.heap (v::ds))
    (cursor : s.reg 80=.ptr v.addr) (nul : s.reg 5=.nil) (link : read s.heap v.addr 4=some (nextAt (scratchIds ds) .nil)) :
    ∃t : Mem,projectRow.exec s=some t ∧ t.reg 80=nextAt (scratchIds ds) .nil ∧ t.heap.keys=s.heap.keys ∧
      read t.heap v.publicId 1=some (nextAt (publicIds ds) .nil) ∧
      read t.heap v.publicId 4=some (nextAt (publicIds ds) .nil) ∧
      (∀i f,i≠v.publicId ∨ (f≠1 ∧ f≠4) → read t.heap i f=read s.heap i f) ∧
      ∀j : Reg,j∉[80,82,84] → t.reg j=s.reg j := by
  obtain ⟨ref,den,_,num,_⟩ := refs v List.mem_cons_self
  have live : v.publicId∈s.heap.keys := Retained.read_live num
  let a := s.put 82 (.ptr v.publicId)
  let b := a.put 80 (nextAt (scratchIds ds) .nil)
  let c := b.put 84 (nextAt (publicIds ds) .nil)
  let d : Mem := {c with heap:=setField s.heap v.publicId 1 (nextAt (publicIds ds) .nil)}
  let t : Mem := {d with heap:=setField d.heap v.publicId 4 (nextAt (publicIds ds) .nil)}
  have ae : (load 80 2 82 : Code).exec s=some a := read_exec cursor ref
  have be : (load 80 4 80 : Code).exec a=some b := read_exec cursor link
  have ce : (dereference 84).exec b=some c := dereference_exec b 84 ds (fun r m => refs r (.tail _ m)) rfl nul
  have w : (putField 82 1 84).exec c=some d := putField_exec (by rfl) live
  have alive : v.publicId∈d.heap.keys := by simpa [d,set_keys] using live
  have w' : (putField 82 4 84).exec d=some t := putField_exec (by rfl) alive
  refine ⟨t,by simp only [projectRow,Script.exec,ae,be,ce,w,w',Option.bind_some],rfl,by simp [d,t,set_keys],
    ?_,?_,?_,?_⟩
  · simp [t,d,set_read live,set_read alive]
  · simp [t,set_read alive]
  · intro i f ne
    exact (read_set_other _ _ _ _ _ _ (ne.imp_right And.right)).trans (read_set_other _ _ _ _ _ _ (ne.imp_right And.left))
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    simp [t,d,c,b,a,Store.put,ne]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
