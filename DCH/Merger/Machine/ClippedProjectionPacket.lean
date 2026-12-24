module

public import DCH.Merger.Machine.ClippedCoordinates
public import DCH.Merger.Machine.ClippedMarkBirths
import Mathlib.Tactic

/-! Publish all projected source samples from the linked marked packet.
Each sample occupies the permanent vertex row allocated for that occurrence. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay SpliceView SharedHandle
open scoped Classical

def SampleFrame (h k : Storage) (rows : List ℕ) := k.keys=h.keys ∧
  ∀i f,i∉rows ∨ f≠3 ∧ f≠4 ∧ f≠5 → read k i f=read h i f

theorem SampleFrame.stored {h k rows q d next} (frame : SampleFrame h k rows) (s : Occurrence.Stored q d h next) :
    q.Stored d k next :=
  ⟨(frame.2 _ _ (.inr (by decide))).trans s.base,(frame.2 _ _ (.inr (by decide))).trans s.x,
    (frame.2 _ _ (.inr (by decide))).trans s.y,(frame.2 _ _ (.inr (by decide))).trans s.handle,
    (frame.2 _ _ (.inr (by decide))).trans s.room,(frame.2 _ _ (.inr (by decide))).trans s.book,
    (frame.2 _ _ (.inr (by cases d <;> decide))).trans s.offset,(frame.2 _ _ (.inr (by decide))).trans s.next,frame.1 ▸ s.record⟩

theorem SampleFrame.stream {h k rows d next ks} (frame : SampleFrame h k rows) (s : Stream d h next ks) :
    Stream d k next ks := by
  induction ks with
  | nil => trivial
  | cons q qs ih => exact ⟨frame.stored s.1,ih s.2⟩

def projectRoots : Code := .seq (load 163 1 168) (load 163 2 183)
def projectStep (d : Bool) := Routine.seq 5 ((readOccurrence d).code 5) <| Routine.seq 5 (projectRoots.code 5) <|
  Routine.seq 5 (placeProjection.code 5) (verifyEnd.code 5)
def projectLoop (d : Bool) := Routine.repeatWhile continue_ 5 (projectStep d)
def projectPacket (d : Bool) := Routine.seq 5 (birthsInit.code 5) (projectLoop d)
def perProjection (d : Bool) := (readOccurrence d).cost+projectRoots.cost+placeProjection.cost+verifyEnd.cost+5
def projectionScratch := scratch++[183,184,185,186,187]

/-- A single source-shell visit follows the stored strict owner and its
permanent output slot, then initializes the homogeneous coordinates. -/
theorem project_step (s : Mem) {v : SpliceView} (opts : AnchorOwners v) (addr : Shortcut→ℕ) (q : Occurrence)
    (d : Bool) (next : Word) (data : q.Stored d s.heap next) (cur : s.reg 157=.ptr q.shell.addr)
    (nul : s.reg 5=.nil) (eqs : ∀k∈opts.candidates,Equation s.heap addr k)
    (target : read s.heap q.record 2=some (.ptr q.vertex)) (live : q.vertex∈s.heap.keys)
    (owner : read s.heap q.record 1=some (name ((opts.mark q.shell.point).owner.map addr))) :
    ∃w,(projectStep d).Runs s w (perProjection d-2) s.size ∧ Sample w.heap q.vertex (opts.mark q.shell.point).project ∧
      SampleFrame s.heap w.heap [q.vertex] ∧ w.reg 157=next ∧ activeFlag w ∧
      ∀j : Reg,j∉projectionScratch → w.reg j=s.reg j := by
  let m := opts.mark q.shell.point
  obtain ⟨a,fetch,h,step,root,x,y,regs⟩ := read_occurrence s d q next data cur
  let b := a.put 168 (name (m.owner.map addr))
  let c := b.put 183 (.ptr q.vertex)
  have one : (load 163 1 168 : Code).exec a=some b := read_exec root (h ▸ owner)
  have two : (load 163 2 183 : Code).exec b=some c := read_exec (show b.reg 163=.ptr q.record from root) (h ▸ target)
  have roots : projectRoots.exec a=some c := by simp only [projectRoots,Script.exec,one,two,Option.bind_some]
  obtain ⟨t,put_,sample,keys,keep,stable⟩ := place_projection c m addr q.vertex x y ((regs 5 (by decide)).trans nul) rfl
    (fun k mem => h ▸ eqs k (List.mem_of_find?_eq_some mem)) rfl (h ▸ live)
  let w := t.put 169 (.scalar (if t.reg 157=t.reg 158 then 0 else 1))
  have full := Routine.seq_runs 5 ((readOccurrence d).sound 5 fetch).1 (Routine.seq_runs 5 (projectRoots.sound 5 roots).1
    (Routine.seq_runs 5 put_ (verifyEnd.sound 5 (verify_end t)).1))
  have ac : c.size=s.size := congrArg (fun v => v.keys.card) h
  have tc : t.size=c.size := congrArg Finset.card keys
  refine ⟨w,full.mono (by simp only [perProjection];omega) (by change max s.size (max c.size (max c.size t.size))≤s.size;omega),
    sample,⟨keys.trans (congrArg Finmap.keys h),fun i f safe => (keep _ _ (safe.imp_left List.mem_singleton.not.mp)).trans (congrArg (fun h => read h i f) h)⟩,
    (stable 157 (by decide)).trans step,rfl,?_⟩
  intro j clear
  simp only [projectionScratch,List.mem_append,not_or,List.mem_cons,List.not_mem_nil,or_false] at clear
  have low := regs j clear.1
  have shared := clear.1
  simp only [scratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at shared
  have remain := stable j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];tauto)
  simpa only [w,Store.put,Function.update_of_ne shared.2.2.2.2.2.2.2.2] using
    remain.trans (show c.reg j=s.reg j by simp [c,b,Store.put,clear,shared,low])

theorem project_loop (s : Mem) {v : SpliceView} (opts : AnchorOwners v) (addr : Shortcut→ℕ) (d : Bool) (ks : List Occurrence)
    (stop : Word) (stream : Stream d s.heap stop ks) (nd : (ks.map Occurrence.vertex).Nodup)
    (eqs : ∀k∈opts.candidates,Equation s.heap addr k) (private_ : ∀k∈opts.candidates,addr k∉ks.map Occurrence.vertex)
    (marks : ∀q∈ks,read s.heap q.record 2=some (.ptr q.vertex) ∧ q.vertex∈s.heap.keys ∧
      read s.heap q.record 1=some (name ((opts.mark q.shell.point).owner.map addr)))
    (different : ∀q∈ks,Word.ptr q.shell.addr≠stop) (arg : s.reg 157=rowWord ks stop) (end_ : s.reg 158=stop)
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (flag : activeFlag s) :
    ∃t,(projectLoop d).Runs s t (perProjection d*ks.length+1) s.size ∧ SampleFrame s.heap t.heap (ks.map Occurrence.vertex) ∧
      (∀q∈ks,Sample t.heap q.vertex (opts.mark q.shell.point).project) ∧ ∀j : Reg,j∉projectionScratch → t.reg j=s.reg j := by
  induction ks generalizing s with
  | nil =>
    have off : continue_.target s=some false := by
      change s.reg 157=stop at arg;simp only [activeFlag,arg,end_,ite_true] at flag
      norm_num [continue_,Comparison.target,zero,flag]
    exact ⟨s,by simpa [projectLoop] using (Routine.while_done (reg:=5) (body:=projectStep d) off),
      ⟨rfl,fun _ _ _ => rfl⟩,by simp,fun _ _ => rfl⟩
  | cons q qs ih =>
    have at_ : s.reg 157=.ptr q.shell.addr := arg
    have on : continue_.target s=some true := by
      simp only [activeFlag,at_,end_,different q List.mem_cons_self,ite_false] at flag
      norm_num [continue_,Comparison.target,zero,flag]
    obtain ⟨direct,live,own⟩ := marks q List.mem_cons_self
    obtain ⟨w,one,sample,frame,next,flag,regs⟩ := project_step s opts addr q d _ stream.1 at_ nul eqs direct live own
    have off (k) (mem : k∈opts.candidates) : addr k∉[q.vertex] := by
      intro e;exact private_ k mem (List.mem_cons.mpr (.inl (List.mem_singleton.mp e)))
    have coeffs (k) (m : k∈opts.candidates) : Equation w.heap addr k :=
      ⟨(frame.2 _ _ (.inl (off k m))).trans (eqs k m).slope,(frame.2 _ _ (.inl (off k m))).trans (eqs k m).intercept,
        (frame.2 _ _ (.inl (off k m))).trans (eqs k m).denom⟩
    have mark (t) (m : t∈qs) := marks t (.tail _ m)
    obtain ⟨t,tail,commit,output,saved⟩ := ih w (frame.stream stream.2) (List.nodup_cons.mp nd).2 coeffs
      (fun k m _ => private_ k m (.tail _ ‹_›)) (fun z m =>
        ⟨(frame.2 _ _ (.inr (by decide))).trans (mark z m).1,frame.1 ▸ (mark z m).2.1,(frame.2 _ _ (.inr (by decide))).trans (mark z m).2.2⟩)
      (fun z m => different z (.tail _ m)) next ((regs _ (by decide)).trans end_) ((regs _ (by decide)).trans nul)
      ((regs _ (by decide)).trans zero) flag
    have ws : w.size=s.size := congrArg Finset.card frame.1
    refine ⟨t,(Routine.while_step on one tail).mono ?_ (by simp [ws]),⟨commit.1.trans frame.1,?_⟩,?_,fun j m => (saved j m).trans (regs j m)⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one];have : 2≤perProjection d := by cases d <;> decide
      omega
    · intro i f safe
      simp only [List.map_cons,List.mem_cons,not_or] at safe
      exact (commit.2 i f (safe.imp_left And.right)).trans (frame.2 i f (safe.imp_left fun m => List.mem_singleton.not.mpr m.1))
    · intro z hz;rcases List.mem_cons.mp hz with rfl|mem
      · obtain ⟨v,at_,x,y,d⟩ := sample
        have keep (f) := commit.2 z.vertex f (.inl (List.nodup_cons.mp nd).1)
        exact ⟨v,at_,(keep _).trans x,(keep _).trans y,(keep _).trans d⟩
      · exact output z mem

end DCH.Merger.Physical.PaperReplace.ClippedLookup
