module

public import DCH.Merger.Machine.LostEqualityProjectRow

/-! Publish both next links of each changed event, in traversal order,
and keep every payload and every other event link. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish
open scoped Classical

def moreRows : Code := .branch (.equal 80 5) (set 87 0) (set 87 1)
def projectLoop : Routine R F := .repeatWhile (.less 19 87) 5 (.seq 5 (projectRow.code 5) (moreRows.code 5))
def projectList : Routine R F := .seq 5 ((dereference 89).code 5) (.seq 5 (moreRows.code 5) projectLoop)

private theorem more_rows (s : Mem) (nil_ : s.reg 5=.nil) :
    moreRows.exec s=some (s.put 87 (.scalar (if s.reg 80=.nil then 0 else 1))) := by
  by_cases e : s.reg 80=.nil <;> simp [moreRows,Script.exec,Comparison.target,nil_,e,BridgeCode.set,assign,Atom.exec,Assignment.eval]

structure Projected (s t : Mem) (ds : List ComparisonRow) : Prop where
  links : Links t.heap 4 (publicIds ds) .nil
  stream : CertificateDifference.Stream t.heap (ds.map ComparisonRow.source)
  keys : t.heap.keys=s.heap.keys
  frame : ∀i f,i∉publicIds ds ∨ (f≠1 ∧ f≠4) → read t.heap i f=read s.heap i f
  regs : ∀j : Reg,j∉[80,82,84,87] → t.reg j=s.reg j

private theorem project_loop (s : Mem) (ds : List ComparisonRow) (refs : References s.heap ds)
    (cursor : s.reg 80=nextAt (scratchIds ds) .nil) (links : Links s.heap 4 (scratchIds ds) .nil)
    (unique : (publicIds ds).Nodup) (apart : ∀a∈scratchIds ds,a∉publicIds ds)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (test : s.reg 87=.scalar (if s.reg 80=.nil then 0 else 1)) :
    ∃t,projectLoop.Runs s t (15*ds.length+1) s.size ∧ Projected s t ds := by
  induction ds generalizing s with
  | nil =>
    have done_ : (Comparison.less (19 : Reg) 87).target s=some false := by simp [Comparison.target,test,cursor,scratchIds,nextAt,zero]
    exact ⟨s,(Routine.while_done done_).mono (by decide) le_rfl,⟨trivial,trivial,rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩⟩
  | cons x xs ih =>
    have at_ : s.reg 80=.ptr x.addr := cursor
    have go_ : (Comparison.less (19 : Reg) 87).target s=some true := by simp [Comparison.target,test,at_,zero]
    obtain ⟨u,row,next,keys,r1,r4,frame,regs⟩ := project_row s x xs refs at_ nil_ links.1
    let a := u.put 87 (.scalar (if u.reg 80=.nil then 0 else 1))
    have head_ (i) (mem : i∈scratchIds xs) : i≠x.publicId := by
      intro eq;exact apart i (.tail _ mem) (eq ▸ List.mem_cons_self)
    have safe (j : Reg) (ne : j∉[80,82,84,87]) : a.reg j=s.reg j := by
      have off : j≠87 := fun eq => ne (by simp [eq])
      exact (Function.update_of_ne off ..).trans (regs j (by simp_all))
    have tailRefs := References.kept (fun r m => refs r (.tail _ m) : References s.heap xs)
      (fun i f p q => frame i f (.inr ⟨p,q⟩))
    obtain ⟨t,loop,output⟩ := ih a tailRefs next
      (links.2.copy (fun i m => frame i 4 (.inl (head_ _ m)))) (List.nodup_cons.mp unique).2
      (fun i m hit => apart i (.tail _ m) (.tail _ hit))
      ((safe 5 (by decide)).trans nil_) ((safe 19 (by decide)).trans zero) rfl
    have body := Routine.seq_runs 5 (projectRow.sound 5 row).1 (moreRows.sound 5 (more_rows u ((regs 5 (by decide)).trans nil_))).1
    have all_ := Routine.while_step (reg:=5) go_ body loop
    have size : a.size=s.size := congrArg Finset.card keys
    have size' : u.size=s.size := size
    have late (f : Fin F) : read t.heap x.publicId f=read u.heap x.publicId f := output.frame _ f (.inl (List.nodup_cons.mp unique).1)
    have fullframe (i : ℕ) (f : Fin F) (condition : i∉publicIds (x::xs) ∨ (f≠1 ∧ f≠4)) :
        read t.heap i f=read s.heap i f := by
      rcases condition with off|ignore
      · have n : i≠x.publicId ∧ i∉publicIds xs := by simpa [publicIds] using off
        exact (output.frame _ _ (.inl n.2)).trans (frame _ _ (.inl n.1))
      · exact (output.frame _ _ (.inr ignore)).trans (frame _ _ (.inr ignore))
    obtain ⟨d,pos,num,den⟩ := (refs x List.mem_cons_self).2
    have column : CertificateDifference.Column t.heap x.source :=
      ⟨d,pos,(fullframe _ 0 (.inr (by decide))).trans num,(fullframe _ 7 (.inr (by decide))).trans den⟩
    refine ⟨t,all_.mono ?_ ?_,⟨⟨(late 4).trans r4,output.links⟩,⟨column,?_,output.stream⟩,
      output.keys.trans keys,fullframe,fun j n => (output.regs j n).trans (safe j n)⟩⟩
    · change (10+1+2)+2+(15*xs.length+1)≤15*(xs.length+1)+1
      omega
    · change max (max s.size (max s.size u.size)) (max a.size a.size)≤s.size
      simp [size,size']
    · have identity : nextAt (publicIds xs) .nil=Incidence.head (xs.map ComparisonRow.source) := by cases xs <;> rfl
      exact identity ▸ (late 1).trans r1

theorem project_list (s : Mem) (ds : List ComparisonRow) (refs : References s.heap ds)
    (cursor : s.reg 80=nextAt (scratchIds ds) .nil) (links : Links s.heap 4 (scratchIds ds) .nil)
    (unique : (publicIds ds).Nodup) (apart : ∀a∈scratchIds ds,a∉publicIds ds)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t,projectList.Runs s t (15*ds.length+7) s.size ∧ t.reg 89=nextAt (publicIds ds) .nil ∧
      Links t.heap 4 (publicIds ds) .nil ∧ CertificateDifference.Stream t.heap (ds.map ComparisonRow.source) ∧
      t.heap.keys=s.heap.keys ∧ (∀i f,i∉publicIds ds ∨ (f≠1 ∧ f≠4) → read t.heap i f=read s.heap i f) ∧
      ∀j : Reg,j∉[80,82,84,87,89] → t.reg j=s.reg j := by
  let a := s.put 89 (nextAt (publicIds ds) .nil)
  let b := a.put 87 (.scalar (if a.reg 80=.nil then 0 else 1))
  obtain ⟨t,run,out⟩ := project_loop b ds refs cursor links unique apart nil_ zero rfl
  have all_ := Routine.seq_runs 5 ((dereference 89).sound 5 (dereference_exec s 89 ds refs cursor nil_)).1
    (Routine.seq_runs 5 (moreRows.sound 5 (more_rows a nil_)).1 run)
  refine ⟨t,all_.mono (by change 2+1+(2+1+(15*ds.length+1))≤_;omega) (by simp [a,b,Store.put,Store.size]),
    (out.regs 89 (by decide)).trans rfl,out.links,out.stream,out.keys,out.frame,?_⟩
  intro j ne
  have small : j∉[80,82,84,87] := by simp_all
  rw [out.regs j small]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  simp [a,b,Store.put,ne]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
