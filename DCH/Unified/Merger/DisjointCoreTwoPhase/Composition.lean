module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackAll
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule PerturbCmp Filter
open Engine Fusion

variable {I J : Inputs} {K G : Finset Point} {q : Point} {side flip : Bool} {L : List Point}
    {s : State} {xs : List SiteData} {one two : Limits}

/-- Compose the five hardware runs. The intermediate representation
obligations are explicit, including the conversion from closed sites
to open join operands and the ownership split before destruction. -/
theorem twoPhaseCoreRoutine_runs_of_handoffs
    (edit : PerturbedEdit I K side q L J G flip)
    (start : Phase.Valid s xs one.peak one.rays one.picks) (regular : Phase.Regular s xs)
    (archive : ∀ u a i, phaseOneRoutine.Runs s u i one.peak →
      PhaseResult s u xs a one.rays one.picks i →
      ∃ f, JoinedList f u.heap (saved u (arg 3)) a.done)
    (reverse : ∀ u a i f y js v j zs ys, phaseOneRoutine.Runs s u i one.peak →
      PhaseResult s u xs a one.rays one.picks i →
      packAllRoutine.Runs u y (110*js.length+3) u.size → TapeAt y a f js →
      (fuseAllRoutine side).Runs y v j (y.size + space js) → Fused side v f js zs ys →
      Phase.Valid (candidates side v) ys.reverse two.peak two.rays two.picks)
    (retire : ∀ u a i f y js v j zs ys w k b, phaseOneRoutine.Runs s u i one.peak →
      PhaseResult s u xs a one.rays one.picks i →
      packAllRoutine.Runs u y (110*js.length+3) u.size → TapeAt y a f js →
      (fuseAllRoutine side).Runs y v j (y.size + space js) → Fused side v f js zs ys →
      (phaseTwoRoutine side).Runs v w (k+16) two.peak →
      PhaseResult (candidates side v) w ys.reverse b two.rays two.picks k →
      ∃ frame phy m pool es raw, Cleanup.Pending w frame phy m pool es raw I J K G) :
    ∃ t work js a b zs m raw,
      (twoPhaseCoreRoutine side).Runs s t work (peak s one two js) ∧
      Trace side s t xs one two I J K G L work js a b zs m raw := by
  obtain ⟨u,a,i,go,first⟩ := phaseOneRoutine_runs_regular start regular
  obtain ⟨f,rows⟩ := archive _ _ _ go first
  obtain ⟨y,js,packed,_,layout,rep⟩ := packAllRoutine_runs rows (start.zero first.visited)
  obtain ⟨h,tape,split⟩ := layout.rows
  obtain ⟨v,zs,ys,j,join,made,_,len,stop,list,chain,zero,_,fee⟩ :=
    fuseAllRoutine_runs side tape split layout.paths
  have out : Fused side v f js zs ys := ⟨made,stop,list,chain,zero⟩
  obtain ⟨w,b,k,run,last⟩ := phaseTwoRoutine_runs
    (reverse _ _ _ _ _ _ _ _ _ _ go first packed layout join out)
  obtain ⟨frame,phy,m,pool,es,raw,rows⟩ :=
    retire _ _ _ _ _ _ _ _ _ _ _ _ _ go first packed layout join out run last
  obtain ⟨t,clean,head,events,nd,sz,fr,sched,small,nil,dir⟩ := Cleanup.finish_runs edit rows
  have middle : (packAndFuse side).Runs u v (110*js.length+3+1+j) (u.size+space js) :=
    (Routine.seq_runs (port 27) packed join).mono le_rfl (by have := packed.output_size;omega)
  have full := Routine.seq_runs (port 27) go (Routine.seq_runs (port 27) middle
    (Routine.seq_runs (port 27) run clean))
  refine ⟨t,_,js,a,b,zs,m,raw,full.mono le_rfl ?_,⟨u,v,w,f,ys,i,_,k,frame,phy,pool,es,
    go,middle,run,clean,rfl,first,⟨y,packed,layout⟩,out,last,rows,⟨head,events,nd,sched,small⟩,nil,dir,sz,fr⟩,
    telescope _ _ first layout.transfer fee len last,rep⟩
  have := go.output_size
  have := run.output_size
  have := peak_le s one two js
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
