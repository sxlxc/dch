module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Publication
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Reclaimed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

variable {side : Bool}

open GuardWindowBridge Schedule PerturbCmp DisjointCoreBack
namespace Engine

variable {s t : State} {xs zs : List SiteData} {one two : Limits} {I J : Inputs}
  {K G : Finset Point} {L : List Point} {work m : ℕ} {js : List Fusion.Job}
  {a b : Phase.Queue} {raw : List Event}

theorem Trace.peak_bound (trace : Trace side s t xs one two I J K G L work js a b zs m raw) :
    (twoPhaseCoreRoutine side).Runs s t work (max (one.peak + Fusion.space js) two.peak) := by
  obtain ⟨u,v,w,_,_,_,_,_,_,_,_,_,first,join,last,clean,rfl,_⟩ := trace.stages
  have go := Routine.seq_runs (port 27) first (Routine.seq_runs (port 27) join
    (Routine.seq_runs (port 27) last clean))
  exact go.mono le_rfl (by have := first.output_size;have := last.output_size;omega)

theorem selected_size (xs : List SiteData) : (selectedSites xs).card ≤ 2*xs.length := by
  unfold selectedSites
  refine (List.toFinset_card_le _).trans ((List.length_filterMap_le ..).trans ?_)
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil];omega

/-- The reserve is charged directly to the opened sites. This bound also
covers unpaired jobs and initially awaiting selections. -/
theorem Trace.opened_bill (trace : Trace side s t xs one two I J K G L work js a b zs m raw)
    (initial : List SiteData) :
    work + archiveReserve zs.reverse + archiveReserve b.done +
      extra_core * (newlySelected initial zs.reverse b.done).card ≤
    archiveReserve xs + C_tp * (units xs js a b m raw.length + 4*js.length+b.picked) := by
  obtain ⟨_,_,_,_,ys,_,_,_,_,_,_,_,_,_,_,_,_,_,_,joined,last,_⟩ := trace.stages
  have len := last.settled.2
  rw [List.length_reverse] at len
  have count := joined.cells.length
  have bound : (newlySelected initial zs.reverse b.done).card ≤ 4*js.length + 2*b.picked := by
    have sub := (Finset.card_le_card (Finset.sdiff_subset (s:=selectedSites (zs.reverse ++ b.done))
      (t:=selectedSites initial))).trans (selected_size _)
    rw [List.length_append,List.length_reverse] at sub
    unfold newlySelected
    omega
  have price : extra_core ≤ C_tp := by unfold C_tp Phase.pickPrice; omega
  have sel := Nat.mul_le_mul_left extra_core bound
  have fee := Nat.mul_le_mul_right (4*js.length + b.picked) price
  have bill := trace.bill.trans (Nat.add_le_add_left (estimate ..) _)
  rw [Nat.mul_add extra_core] at bill
  rw [show 4*js.length + 2*b.picked = 4*js.length + b.picked + b.picked by omega,Nat.mul_add] at sel
  rw [Nat.add_assoc (units ..),Nat.mul_add C_tp]
  omega

theorem Trace.reclaimed (trace : Trace side s t xs one two I J K G L work js a b zs m raw) :
    ∃ w frame base phy pool es,
      Cleanup.Pending w frame phy m pool es raw I J K G ∧
      Split frame (Emit.eventHeap raw) base ∧
      Split t.heap (Emit.eventHeap (Emit.collect raw [])) base ∧
      t.size + raw.length + m = w.size + (Emit.collect raw []).length ∧
      ScheduleOutput t phy pool es (Emit.collect raw []) I J K G L ∧
      ∀ g, DirectoryAt w frame phy g es raw →
        ∃ f, Nonempty (QueueInput (queueMem t) (Emit.collect raw []) f phy) := by
  obtain ⟨_,_,w,_,_,_,_,_,frame,phy,pool,es,_,_,_,_,_,_,_,_,_,pre,out,nil,dir,sz,fr⟩ :=
    trace.stages
  obtain ⟨base,sp⟩ := Emit.stream_split pre.src
  exact ⟨w,frame,base,phy,pool,es,pre,sp,pre.reclaimed out sz fr sp,sz,out,
    fun _ data => queue_ready pre out nil dir fr data⟩

end Engine

end DCH.Unified.Merger.DisjointCoreTwoPhase
