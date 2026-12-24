module

public import DCH.Merger.Machine.LostEqualityChangedRows

/-! Turn both scratch differences into public event lists. The program
follows only the physical links returned by the preceding comparison. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode
open CertificateDifference (Ordered)
open scoped Classical

def enterProjection : Code := assign (.copy 42 80)
def switchProjection : Code := .seq (assign (.copy 89 42)) (assign (.copy 20 80))
def leaveProjection : Code := assign (.copy 89 20)
def projectQueues : Routine R F := .seq 5 (enterProjection.code 5) (.seq 5 projectList
  (.seq 5 (switchProjection.code 5) (.seq 5 projectList (leaveProjection.code 5))))

private theorem public_thread {h : Storage} {ds : List ComparisonRow} (src : CertificateDifference.Stream h (ds.map ComparisonRow.source)) :
    Links h 1 (publicIds ds) .nil := by
  induction ds with
  | nil => trivial
  | cons x xs ih =>
    have eq : Incidence.head (xs.map ComparisonRow.source)=nextAt (publicIds xs) .nil := by cases xs <;> rfl
    exact ⟨eq ▸ src.2.1,ih src.2.2⟩

structure PublicQueues (s t : Mem) (lost born : List ComparisonRow) : Prop where
  lostHead : t.reg 42=nextAt (publicIds lost) .nil
  lostLinks : Links t.heap 4 (publicIds lost) .nil
  bornHead : t.reg 20=nextAt (publicIds born) .nil
  bornLinks : Links t.heap 4 (publicIds born) .nil
  bornStream : CertificateDifference.Stream t.heap (born.map ComparisonRow.source)
  lostNext : Links t.heap 1 (publicIds lost) .nil
  bornNext : Links t.heap 1 (publicIds born) .nil
  keys : t.heap.keys=s.heap.keys
  frame : ∀i f,i∉publicIds lost++publicIds born ∨ (f≠1 ∧ f≠4) → read t.heap i f=read s.heap i f
  regs : ∀j : Reg,j∉[20,42,80,82,84,87,89] → t.reg j=s.reg j

theorem project_queues {base s : Mem} {xs ys} (comparison : ComparisonResult base s xs ys)
    (ox : Ordered (xs.map ComparisonRow.key)) (oy : Ordered (ys.map ComparisonRow.key))
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ (t : Mem) (lost born : List ComparisonRow),projectQueues.Runs s t (15*(lost.length+born.length)+23) s.size ∧
      SelectedRows xs ys lost ∧ SelectedRows ys xs born ∧ PublicQueues s t lost born := by
  obtain ⟨lost,old⟩ := select_rows xs ys
  obtain ⟨born,new_⟩ := select_rows ys xs
  have lsource (x) (m : x∈lost) := List.mem_append_left ys (old.subset x m)
  have rsource (x) (m : x∈born) := List.mem_append_right xs (new_.subset x m)
  have separate {a b : List ComparisonRow} (sa : ∀r∈a,r∈xs++ys) (sb : ∀r∈b,r∈xs++ys) (i) (m : i∈scratchIds a) : i∉publicIds b := by
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp m
    rintro hit
    obtain ⟨q,sub,eq⟩ := List.mem_map.mp hit
    exact comparison.scratch r (sa r rm) (eq ▸ comparison.sources q (sb q sub))
  let a := s.put 80 (s.reg 42)
  have start : enterProjection.exec s=some a := rfl
  obtain ⟨u,left,hd,links,oldStream,keys,frame,regs⟩ := project_list a lost (old.refs comparison.oldRows)
    (old.scratch.symm ▸ comparison.lost) (old.scratch.symm ▸ comparison.lostThread)
    (old.unique ox oy comparison.oldRows) (separate lsource lsource) nil_ zero
  let b := (u.put 42 (u.reg 89)).put 80 (u.reg 20)
  have switch_ : switchProjection.exec u=some b := rfl
  have rightRefs : References b.heap born := (new_.refs comparison.newRows).kept (fun i f p q => frame i f (.inr ⟨p,q⟩))
  have rightLinks : Links b.heap 4 (scratchIds born) .nil := (new_.scratch.symm ▸ comparison.bornThread).copy
    (fun i m => frame i _ (.inl (separate rsource lsource i m)))
  obtain ⟨v,right,hd',links',stream,keys',frame',regs'⟩ := project_list b born rightRefs
    ((regs 20 (by decide)).trans (new_.scratch.symm ▸ comparison.born)) rightLinks
    (new_.unique oy ox comparison.newRows) (separate rsource rsource) ((regs 5 (by decide)).trans nil_) ((regs 19 (by decide)).trans zero)
  let t := v.put 20 (v.reg 89)
  have finish_ : leaveProjection.exec v=some t := rfl
  have all_ := Routine.seq_runs 5 (enterProjection.sound 5 start).1 (Routine.seq_runs 5 left
    (Routine.seq_runs 5 (switchProjection.sound 5 switch_).1 (Routine.seq_runs 5 right (leaveProjection.sound 5 finish_).1)))
  have us : u.size=s.size := congrArg Finset.card keys
  have vs : v.size=u.size := congrArg Finset.card keys'
  refine ⟨t,lost,born,all_.mono ?_ ?_,old,new_,⟨(regs' 42 (by decide)).trans hd,
    links.copy (fun i m => frame' _ _ (.inl (old.disjoint new_ ox oy comparison.oldRows comparison.newRows i m))),
    hd',links',stream,(public_thread oldStream).copy (fun i m => frame' _ _ (.inl (old.disjoint new_ ox oy comparison.oldRows comparison.newRows i m))),
    public_thread stream,keys'.trans keys,?_,?_⟩⟩
  · change 1+1+(15*lost.length+7+1+(3+1+(15*born.length+7+1+1)))≤_
    omega
  · change max s.size (max s.size (max u.size (max u.size v.size)))≤_
    simp [vs,us]
  · intro i f guard
    rcases guard with off|unchanged
    · obtain ⟨l,r⟩ := not_or.mp (fun hit => off (List.mem_append.mpr hit))
      exact (frame' i f (.inl r)).trans (frame i f (.inl l))
    · exact (frame' i f (.inr unchanged)).trans (frame i f (.inr unchanged))
  · intro j ne
    have small : j∉[80,82,84,87,89] := by simp_all
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    simp [t,b,a,Store.put,ne,regs' j small,regs j small]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
