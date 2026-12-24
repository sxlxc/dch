module

public import DCH.Merger.Machine.LostEqualityCopyRow

/-! Read the marked site interval once, producing a temporary homogeneous
comparison stream with a pointer back to each actual public crossing. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open Historical PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish
open scoped Classical

def ComparisonRow.source (v : ComparisonRow) := (v.publicId,v.column)
def eventValue (ends : Point→EndRow) (k : SiteKey) := (crossingOf k).map (fun p => ((ends p).addr,(ends p).column))
def readSite : Code := .seq (load 80 4 83) (load 80 1 80)
def copySite : Routine R F := .seq 5 (readSite.code 5) (.branch (.equal 83 5) (.skip R F) copyColumn)
def copyCheck : Code := .branch (.equal 80 81) (set 87 0) (set 87 1)
def siteLoop : Routine R F := .repeatWhile (.less 19 87) 5 (.seq 5 copySite (copyCheck.code 5))
def copySites : Routine R F := .seq 5 (copyCheck.code 5) siteLoop

private theorem check_site (s : Mem) : copyCheck.exec s=some (s.put 87 (.scalar (if s.reg 80=s.reg 81 then 0 else 1))) := by
  by_cases eq : s.reg 80=s.reg 81 <;> simp [copyCheck,Script.exec,Comparison.target,eq,BridgeCode.set,assign,Atom.exec,Assignment.eval]

private def copySafe (j : Reg) := j∉([80,82,83,84,85,86,87] : List Reg)

private theorem copy_site (s : Mem) (P : Set ℕ) (ends : Point→EndRow) (k : SiteKey) (v : SiteRow) (next : Word)
    (mark : Mark s.heap P ends k v) (link : read s.heap v.addr 1=some next) (at_ : s.reg 80=.ptr v.addr)
    (before : List ComparisonRow) (st : ComparisonRows s.heap before) (top : s.reg 82=comparisonHead before)
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ (t : Mem) (out : List ComparisonRow),copySite.Runs s t 25 (s.size+out.length) ∧ out.map ComparisonRow.source=(eventValue ends k).toList ∧
      Allocated s.heap t.heap (out.map ComparisonRow.addr) ∧ ComparisonRows t.heap (out++before) ∧
      t.reg 82=comparisonHead (out++before) ∧ t.reg 80=next ∧ ∀j,copySafe j → t.reg j=s.reg j := by
  let a := s.put 83 (crossingWord ends k)
  let b := a.put 80 next
  have readBoth : readSite.exec s=some b := by
    have readId : (load 80 4 83 : Code).exec s=some a := read_exec at_ mark.publicId
    have step : (load 80 1 80 : Code).exec a=some b := read_exec (s:=a) at_ link
    simp only [readSite,Script.exec,readId,Option.bind_some,step]
  have held (j : Reg) (keep : copySafe j) : b.reg j=s.reg j := by
    unfold copySafe at keep
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
    simp [b,a,Store.put,keep]
  cases fork : crossingOf k with
  | none =>
    have flag : (Comparison.equal (83 : Reg) 5).target b=some true := by simp [Comparison.target,b,a,Store.put,crossingWord,fork,name,nul]
    have call := Routine.seq_runs 5 (readSite.sound 5 readBoth).1 (Routine.branch_runs (P:=Routine.skip R F) (Q:=copyColumn) flag (Routine.skip_runs b))
    exact ⟨b,[],call.mono (by decide) (by change max s.size (max s.size s.size)≤s.size+0;simp),by simp [eventValue,fork],.nil,st,top,rfl,held⟩
  | some p =>
    have ptr : b.reg 83=.ptr (ends p).addr := by simp [b,a,Store.put,crossingWord,fork,name]
    have flag : (Comparison.equal (83 : Reg) 5).target b=some false := by simp [Comparison.target,ptr,show b.reg 5=.nil from nul]
    have record := (mark.crossing p (by simp [fork])).2
    obtain ⟨t,v',copy,id,col,rows,alloc,head_,keep⟩ := copy_column b (ends p) record before st top ptr zero
    have call := Routine.seq_runs 5 (readSite.sound 5 readBoth).1 (Routine.branch_runs (P:=Routine.skip R F) (Q:=copyColumn) flag copy)
    refine ⟨t,[v'],call.mono (by decide) (by change max s.size (max s.size (s.size+1))≤s.size+1;omega),by simp [eventValue,fork,ComparisonRow.source,id,col],
      alloc,rows,head_,(keep 80 (by decide)).trans rfl,?_⟩
    intro j hj
    exact (keep j (by unfold copySafe at hj;simp_all)).trans (held j hj)

private theorem allocations_join {a b c : Storage} {xs ys} (l : Allocated a b xs) (r : Allocated b c ys) :
    Allocated a c (ys++xs) := by
  induction r with
  | nil => exact l
  | push _ i rec fresh ih => exact .push ih i rec fresh

private theorem copy_loop (s : Mem) (P : Set ℕ) (ends : Point→EndRow) (xs : List SiteRow) (ks : List SiteKey)
    (stop : Word) (st : Segment s.heap stop xs) (marks : Marks s.heap P ends ks xs)
    (old : List ComparisonRow) (prior : ComparisonRows s.heap old) (top : s.reg 82=comparisonHead old)
    (at_ : s.reg 80=headTo stop xs) (end_ : s.reg 81=stop) (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (test : s.reg 87=.scalar (if s.reg 80=s.reg 81 then 0 else 1)) :
    ∃ (t : Mem) (out : List ComparisonRow),siteLoop.Runs s t (30*xs.length+1) (s.size+(ks.filterMap (eventValue ends)).length) ∧
      out.map ComparisonRow.source=(ks.filterMap (eventValue ends)).reverse ∧ Allocated s.heap t.heap (out.map ComparisonRow.addr) ∧
      ComparisonRows t.heap (out++old) ∧ t.reg 82=comparisonHead (out++old) ∧ t.reg 80=stop ∧ ∀j,copySafe j → t.reg j=s.reg j := by
  induction xs generalizing s ks old with
  | nil =>
    cases marks
    have no : (Comparison.less (19 : Reg) 87).target s=some false := by simp [Comparison.target,test,at_,end_,headTo,zero]
    exact ⟨s,[],(Routine.while_done no).mono (by decide) (by simp),rfl,.nil,prior,top,at_,fun _ _ => rfl⟩
  | cons row xs ih =>
    cases marks with | @cons key _ ks _ mark tail =>
    have go_ : (Comparison.less (19 : Reg) 87).target s=some true := by simp [Comparison.target,test,at_,end_,headTo,st.2.1,zero]
    obtain ⟨u,hd,step,values,al,done_,cur,advance,hold⟩ := copy_site s P ends key row (headTo stop xs) mark st.1.1 at_ old prior top nul zero
    let t := u.put 87 (.scalar (if u.reg 80=u.reg 81 then 0 else 1))
    have copySafe_ (j : Reg) (hj : copySafe j) : t.reg j=s.reg j := by
      have off : j≠87 := fun eq => hj (by simp [eq])
      exact (Function.update_of_ne off ..).trans (hold j hj)
    have tsize : t.size=s.size+hd.length := by change u.heap.keys.card=s.heap.keys.card+_;simpa only [List.length_map] using al.size
    have count := congrArg List.length values
    simp only [List.length_map] at count
    have split_ : (key::ks).filterMap (eventValue ends)=(eventValue ends key).toList++ks.filterMap (eventValue ends) := by
      cases e : eventValue ends key <;> simp [e]
    obtain ⟨v,back,loop,hs,bs,stored,head_,last,regs⟩ := ih t ks (st.2.2.allocated al) (Marks.allocated al tail) (hd++old) done_ cur advance
      ((copySafe_ _ (by unfold copySafe;decide)).trans end_) ((copySafe_ _ (by unfold copySafe;decide)).trans nul) ((copySafe_ _ (by unfold copySafe;decide)).trans zero) rfl
    have body := Routine.seq_runs 5 step (copyCheck.sound 5 (check_site u)).1
    have call := Routine.while_step (reg:=5) go_ body loop
    refine ⟨v,back++hd,call.mono (by change (25+1+2)+2+(30*xs.length+1)≤30*(xs.length+1)+1;omega) ?_,?_,?_,?_,?_,last,fun j mj => (regs j mj).trans (copySafe_ j mj)⟩
    · rw [split_,List.length_append,←count]
      change max (max s.size (max (s.size+hd.length) t.size)) (max t.size (t.size+_))≤_
      rw [tsize];omega
    · rw [List.map_append,hs,values,split_,List.reverse_append]
      cases eventValue ends key <;> rfl
    · rw [List.map_append]
      exact allocations_join al bs
    · simpa only [List.append_assoc] using stored
    · simpa only [List.append_assoc] using head_

theorem copy_sites (s : Mem) (P : Set ℕ) (ends : Point→EndRow) (xs : List SiteRow) (ks : List SiteKey)
    (stop : Word) (st : Segment s.heap stop xs) (marks : Marks s.heap P ends ks xs)
    (at_ : s.reg 80=headTo stop xs) (end_ : s.reg 81=stop) (empty : s.reg 82=.nil)
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ (t : Mem) (rows : List ComparisonRow),copySites.Runs s t (30*xs.length+4) (s.size+rows.length) ∧
      rows.map ComparisonRow.source=(ks.filterMap (eventValue ends)).reverse ∧
      Allocated s.heap t.heap (rows.map ComparisonRow.addr) ∧ ComparisonRows t.heap rows ∧
      CertificateDifference.Stream t.heap (rows.map ComparisonRow.key) ∧ t.reg 82=comparisonHead rows ∧
      t.reg 80=stop ∧ (∀j : Reg,j∉[80,82,83,84,85,86,87] → t.reg j=s.reg j) := by
  let u := s.put 87 (.scalar (if s.reg 80=s.reg 81 then 0 else 1))
  obtain ⟨t,rows,run,values,al,stored,top,last,kept⟩ := copy_loop u P ends xs ks stop st marks [] trivial empty at_ end_ nul zero rfl
  have size := congrArg List.length values
  simp only [List.length_map,List.length_reverse] at size
  have done_ := Routine.seq_runs 5 (copyCheck.sound 5 (check_site s)).1 run
  simp only [List.append_nil] at stored top
  refine ⟨t,rows,done_.mono (by change 2+1+(30*xs.length+1)≤_;omega)
    (by change max s.size (s.size+_)≤_;rw [size];omega),values,al,stored,stored.stream,top,last,?_⟩
  intro j ne
  have off : j≠87 := fun eq => ne (by simp [eq])
  exact (kept j ne).trans (Function.update_of_ne off ..)

end DCH.Merger.Physical.PaperReplace.EqualityIndex
