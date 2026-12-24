module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.MixedBill
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalOutput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Engine Fusion Dispatch
open scoped Classical

open GuardWindowBridge Schedule PerturbCmp Filter DisjointCoreBack

variable {s : State} {d : WindowData} {I J : Inputs} {K G : Finset Point} {L : List Point}
    {old : ℕ} {xs : List SiteData} {q : Point} {side flip : Bool} {one two : Limits}
    {A B : Params → List Point} {U V : Params → Finset Shortcut} {x : Data}

/-- Physical and geometric evidence still needed at the end of the reverse sweep.
The retired chain and the directory register follow from the machine runs. -/
structure FinalRows (w : State) (d : WindowData) (x : Data) (left right : List SiteData)
    (I J : Inputs) (K G : Finset Point) (A B : Params → List Point)
    (U V : Params → Finset Shortcut) : Prop where
  events : ∃ raw pool phy base, LocalSearch.Stream w.heap phy pool d.entries raw ∧
    saved w (Emit.source 3) = headE raw ∧ (raw.map Event.slot).Nodup ∧
    (∀ᶠ τ in levels, Emit.Occurrences raw τ (painted τ I K) (painted τ J G)) ∧
    Split w.heap (Emit.eventHeap raw) base ∧ Split base d.directory phy ∧
    ∀ z ∈ left ++ right, Clean base z
  forward : ∀ᶠ τ in levels, Archive.Publication τ (A τ) (B τ) (V τ) left
  reverse : ∀ᶠ τ in levels, Archive.Publication τ (B τ) (A τ) (U τ) right
  lo : Oriented x false left
  hi : Oriented x true right

theorem twoPhaseCoreRoutine_runs_mixed_of_handoffs
    (input : OpenedFrame s d J G old xs) (edit : PerturbedEdit I K side q L J G flip)
    (initial : Phase.origins xs ⊆ selectedSites d.windowSites)
    (start : Phase.Valid s xs one.peak one.rays one.picks) (regular : Phase.Regular s xs)
    (pack : ∀ u a i, phaseOneRoutine.Runs s u i one.peak →
      PhaseResult s u xs a one.rays one.picks i →
      ∃ f jobs kept, Mixed f u.heap (front (a.done.map SiteData.addr))
        a.done jobs kept)
    (reverse : ∀ u a i f jobs kept v js g zs ys j, phaseOneRoutine.Runs s u i one.peak →
      PhaseResult s u xs a one.rays one.picks i →
      Mixed f u.heap (front (a.done.map SiteData.addr)) a.done jobs kept →
      (packAndFuse side).Runs u v j (u.size + space js) → Fused side v g js zs ys →
      Retained f .nil g (saved v (cell 31)) kept.reverse → jobs.reverse.Forall₂ Represents js →
      (∀ z ∈ js, z.revLo.kind = .equality ∧ z.revHi.kind = .equality) ∧
      Phase.Valid (candidates side v) ys.reverse two.peak two.rays two.picks ∧
      ∀ w b k, (phaseTwoRoutine side).Runs v w (k+16) two.peak →
        PhaseResult (candidates side v) w ys.reverse b two.rays two.picks k →
        FinalRows w d x (kept.reverse ++ zs.reverse) b.done I J K G A B U V) :
    ∃ t work js, ∃ a b : Phase.Queue, ∃ left : List SiteData, ∃ raw phy, ∃ w : State,
      let events := Emit.collect raw []
      (twoPhaseCoreRoutine side).Runs s t work (peak s one two js) ∧
      work + archiveReserve left + archiveReserve b.done +
        extra_core * (newlySelected d.windowSites left b.done).card ≤
        archiveReserve xs + C_tp * (1 + left.length + b.done.length + volume js +
          a.tested + b.tested + raw.length) ∧
      Split t.heap (Emit.eventHeap events) (d.directory ∪ phy) ∧ d.directory.Disjoint phy ∧
      Split w.heap (Emit.eventHeap raw) (d.directory ∪ phy) ∧
      t.size + raw.length = w.size + events.length ∧
      (∃ f, Nonempty (QueueInput (queueMem t) events f phy)) ∧ events.length ≤ 2*L.length+12 ∧
      Oriented x false left ∧ Oriented x true b.done ∧
      ∀ᶠ τ in levels, TwoPhaseOutput t τ (A τ) (B τ) (U τ) (V τ) left b.done events I J K G L := by
  obtain ⟨u,a,i,run,first⟩ := phaseOneRoutine_runs_regular start regular
  obtain ⟨f,jobs,kept,rows⟩ := pack _ _ _ run first
  obtain ⟨v,js,g,zs,ys,j,middle,built,ret,rep,bank,_,fee⟩ := phaseOne_to_fuse_mixed side input first rows
  obtain ⟨ends,valid,finish⟩ := reverse _ _ _ _ _ _ _ _ _ _ _ _ run first rows middle built ret rep
  obtain ⟨w,b,k,back,last⟩ := phaseTwoRoutine_runs valid
  obtain ⟨⟨raw,pool,phy,base,stream,head,nd,geo,events,dir,clean⟩,left,right,lo,hi⟩ :=
    finish _ _ _ back last
  obtain ⟨pre,tape⟩ := phaseTwo_to_cleanup_rows input bank last.visited stream head nd geo events dir
  obtain ⟨t,done_,split,size,_,queue,small,out⟩ :=
    Cleanup.finish_publication edit pre tape events clean left right
  have go := Routine.seq_runs (port 27) run (Routine.seq_runs (port 27) middle
    (Routine.seq_runs (port 27) back done_))
  refine ⟨t,_,js,a,b,kept.reverse ++ zs.reverse,raw,phy,w,go.mono le_rfl ?_,?_,
    by rwa [← dir.eq],dir.sep,by rwa [← dir.eq],by simpa using size,queue,small,lo,hi,out⟩
  · have := run.output_size
    have := back.output_size
    have := peak_le s one two js
    omega
  have price := mixed_bill raw.length first rows rep built fee last ends initial
  have count := rows.reserve.2
  have len := rep.length_eq
  have tail := last.settled.2
  have hd := first.settled.2
  have := built.cells.length
  rw [List.length_reverse] at len tail
  apply price.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  simp only [units,List.length_append,List.length_reverse]
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
