module
public import DCH.Unified.Merger.TwoPhaseEngine.EmptyPause
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Refine
open Archive
open SplitterFast (fastSplitter)
variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {x : Data} {sd : Bool} {τ : Params} {s t u : State} {g : Heap} {w : Word}
  {n k limit : ℕ}

variable {j : Job S T H} {query : PayloadQuery j.state j.a j.d}

theorem Source.dispatch (src : Source x sd τ s j w g n) (q : PayloadQuery j.state j.a j.d) :
    ∃ t k sites, popProbe.Runs s t (k+64) (j.cap s) ∧
      k + archiveReserve sites ≤ siteReserve j.z + probeFee + 129 ∧
      ((∃ y, ∃ stop : PayloadPause q, sites = [y] ∧ Parked x sd τ (Phase.ready s w) t j w y stop ∧
        t.reg (port 0) = t.reg (slot (arg 8))) ∨
       (∃ i l r, q.colors.Uncolored (i+1) ∧ Fork s t j w g n i l r ∧ sites = [l.site,r.site] ∧
        t.reg (port 0) ≠ t.reg (slot (arg 8)) ∧ Access.Origins (x.lane sd) [l.site,r.site])) := by
  obtain ⟨p,b,l,r,a,d,lane,ls,rs,c,hdr,lo,hi,frames,bits,shrink,oracle,cur,inner,correct,rfl⟩ :=
    src.fields
  obtain ⟨prep,_,_,_,pos⟩ := Phase.prepare_runs src.head hdr
  obtain ⟨u,run,bank,eq,props⟩ := popAndClassifyRoutine_runs pos hdr lo hi
  have pop : Dispatch.Popped (Phase.ready s w) u j.z p b l r w :=
    ⟨eq,bank,props.1,props.2.1,props.2.2.1,props.2.2.2.1,props.2.2.2.2,run.output_size⟩
  have first : popCandidate.Runs s u 61 s.size :=
    (Routine.seq_runs (port 27) prep run).mono le_rfl (max_le le_rfl prep.output_size)
  have frame := frames u pop
  have test : u.reg (port 7) = u.reg (slot (arg 9)) ↔ j.z.handle = .nil := by
    change (low u).reg 7 = saved u (arg 9) ↔ _
    rw [pop.handle,frame.zero]
  by_cases nil : j.z.handle = .nil
  · have es := (nil_storage frame nil).1
    have len := bits.1
    rw [OracleArray.Slice.length_items,es,List.length_nil] at len
    rcases q.dichotomy with ⟨⟨stop⟩⟩|⟨⟨pivot⟩⟩
    · let y := suspend j.z .nil 0 ∅
      obtain ⟨t,last,push,tail,part⟩ := emptyPause_runs frame nil
      have alt := ifEq_true (Q:=testProbe) (test.mpr nil) last
      have sp := frame.split
      rw [pop.heap] at sp
      have tree : fastSplitter.closed .nil j.z.entries c 0 ∅ := Or.inl ⟨rfl,es,rfl,rfl⟩
      have cl := pause_clean frame.detached src.nd src.lines tree part
      have savedPart := part
      rw [bank] at savedPart
      refine ⟨t,39,[y],(Routine.seq_runs (port 27) first alt).mono (by decide)
        (by rw [Job.cap,ite_eq_left nil];have := first.output_size;omega),?_,
        .inl ⟨y,stop,rfl,⟨push.trans (by rw [bank]),tail,cl,src.lo,src.hi,?_,src.points,rfl,
          ⟨src.plain,fun _ _ => Stamp.Guards.paused tree src.lo src.hi src.points.symm bits⟩,
          g,p,b,l,r,.nil,0,∅,hdr,sp,frame.detached,rfl,savedPart⟩,?_⟩⟩
      · simp only [archiveReserve,List.map_singleton,List.sum_singleton,siteReserve,y,suspend,
          SiteData.install,Nat.mul_zero,Nat.zero_add]
        omega
      · intro z mem
        rw [List.mem_singleton.mp mem]
        exact src.orient j.z List.mem_cons_self
      change t.reg (port 0) = saved t (arg 8)
      rw [tail,push,Function.update_of_ne (by decide : arg 8 ≠ arg 3),frame.tail]
    have := pivot.bound
    omega
  obtain ⟨t,k,sites,go,_,bill,answer⟩ :=
    step_runs frame pop.ptr q bits shrink oracle src.plain cur inner src.nd src.lines
      src.lo src.hi src.points src.orient
  have last := ifEq_false (P:=emptyPause) (mt test.mp nil) (test_runs pop frame.closed go)
  have le := first.output_size
  refine ⟨t,k,sites,(Routine.seq_runs (port 27) first last).mono (by omega)
    (by rw [Job.cap,ite_eq_right nil]; omega),bill,?_⟩
  rcases answer with ⟨stop,y,rfl,push,tail,cl,lo,hi,oriented,pts,side,plain,colors,root,phi,h,eq,part⟩|⟨i,left,right,rfl,held,free,br,len,ori⟩
  · simp only [pushed,List.length_singleton,ite_true] at push
    have sp := frame.split
    rw [pop.heap] at sp
    rw [bank] at part
    refine .inl ⟨y,stop,rfl,⟨push.trans (by rw [bank]),tail,cl,lo,hi,oriented,pts,side,⟨plain,colors⟩,
      g,p,b,l,r,root,phi,h,hdr,sp,frame.detached,eq,part⟩,?_⟩
    change (low t).reg 0 = saved t (arg 8)
    rw [tail,push,Function.update_of_ne (by decide : arg 8 ≠ arg 3),frame.tail]
  have correct : lane = x.lane sd := by
    rcases correct with eq|empty
    · exact eq
    obtain ⟨_,hi,_⟩ := br.geometry free src.rows src.points
    simp [empty] at hi
  rw [correct] at ori
  refine .inr ⟨i,left,right,free,⟨u,bank,held,br,len,p,b,l,r,hdr,pop.heap ▸ frame.split⟩,rfl,?_,ori⟩
  change (low t).reg 0 ≠ saved t (arg 8)
  rw [br.head,held,frame.tail]
  exact fun e => br.off _ (by simp [ColumnRay.Shot.cells]) (src.tail _ e.symm)

end Refine

end DCH.Unified.Merger.TwoPhaseEngine
