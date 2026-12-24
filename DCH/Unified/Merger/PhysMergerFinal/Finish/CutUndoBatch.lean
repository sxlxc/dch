module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutUndoRead
import Mathlib.Tactic

/-! A bounded pass over at most 24 queue headers to save the before-edit routes. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

open SpineFront ArchivePath TaggedLane CutList Extract Crossing Sweep
namespace CutUndo

variable {base old owned beforeHeap ext dst : Heap} {us : List Loc}
  {z : Loc} {lo hi : Loc} {rows : List (Bool × SiteData)} {ls rg : List ℕ}
  {mk : Anchors} {s₀ : SpineFront.Machine} {ws : Port → Word}

open FingerTree24Mut (Step)

variable {c : Cut} {m n : Store 80 10} {id : Fin 24}

variable {is : List (Fin 24)} {zs : List SiteData} {z' : SiteData} {reg : Regs}

def collect : List (Fin 24) → Routine 80 10
  | [] => .skip _ _
  | i :: is => .seq 0 ((takeOne i).toRoutine 0) (collect is)

def Holds (r u : Regs) (is : List (Fin 24)) :=
  ∀ k, k ≠ 1 → (∀ i ∈ is, ∀ n, k ≠ slot i n) → u k = r k

theorem Holds.safe {r s : Regs} (a : Holds r s is) {j : Fin 24} (n : j ∉ is) (k : Fin 3) :
    s (slot j k) = r (slot j k) := by
  refine a _ (aside j k (show (1 : Reg).val < 8 by decide)).symm ?_
  exact fun _ m _ => different (by rintro rfl;contradiction) _ _

theorem Holds.small {r s : Regs} (a : Holds r s is) (k : Reg) (lt : k.val < 8) (ne : k ≠ 1) :
    s k = r k := a k ne (fun j _ n => aside j n lt)

theorem advance (a : Ready m.heap zs) (nil : m.reg 0 = .nil)
    (at_ : m.reg 1 = front (zs.map SiteData.addr)) (j : Fin 24) :
    ∃ n, (takeOne j).exec m = some n ∧ n.heap = m.heap ∧ Kept m.reg n.reg j ∧
      n.reg 1 = front (zs.tail.map SiteData.addr) ∧ Ready n.heap zs.tail ∧
      (Void n.reg j ∨ ∃ z ∈ zs, Has n.reg j z) ∧
      (∀ z ∈ zs, Has n.reg j z ∨ z ∈ zs.tail) := by
  cases zs with
  | nil =>
    obtain ⟨_,run,hp,safe,head,zero⟩ := take_none nil at_ j
    exact ⟨_,run,hp,safe,head,hp.symm ▸ a,.inl zero,by simp⟩
  | cons z zs =>
    obtain ⟨_,run,hp,safe,head,read⟩ := take_one nil at_ a j
    refine ⟨_,run,hp,safe,head,?_,.inr ⟨_,List.mem_cons_self,read⟩,?_⟩
    · rw [hp];exact ⟨a.1.2,fun _ m => a.2 _ (.tail _ m)⟩
    intro _ m
    exact (List.mem_cons.mp m).imp_left (by rintro rfl;exact read)

theorem collect_runs (a : Ready m.heap zs) (nil : m.reg 0 = .nil)
    (at_ : m.reg 1 = front (zs.map SiteData.addr)) (len : zs.length ≤ is.length)
    (nd : is.Nodup) :
    ∃ n, (collect is).Runs m n (32 * is.length + 1) m.size ∧ n.heap = m.heap ∧
      Holds m.reg n.reg is ∧ Taken n.reg is zs := by
  induction is generalizing m zs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    exact ⟨_,(Routine.skip_runs m).mono (by decide) le_rfl,rfl,fun _ _ _ => rfl,
      by constructor <;> simp⟩
  | cons j is ih =>
    obtain ⟨u,step,hp,kept,cur,rest,source,cover⟩ := advance a nil at_ j
    have zero := (kept 0 (by decide) (fun n => aside j n (by decide))).trans nil
    obtain ⟨out,tail,same,safe,done⟩ := ih rest zero cur
      (by simp only [List.length_tail,List.length_cons] at *;omega) (List.nodup_cons.mp nd).2
    have time : (takeOne j).cost ≤ 31 := by simp [takeOne,follow,Step.cost]
    have none : (takeOne j).allocs = 0 := rfl
    have run := (Step.sound _ 0 step).1
    rw [none,Nat.add_zero] at run
    have one := safe.safe (List.nodup_cons.mp nd).1
    refine ⟨_,(Routine.seq_runs 0 run tail).mono (by simp only [List.length_cons];omega)
      (max_le le_rfl run.output_size),same.trans hp,?_,?_,?_⟩
    · intro k ne off
      exact (safe k ne (fun i hi => off i (.tail _ hi))).trans (kept k ne (off j List.mem_cons_self))
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|mi
      · simpa only [Void,Has,visits,one] using source
      exact (done.source _ mi).imp_right (by
        rintro ⟨z,mz,ok⟩;exact ⟨_,List.mem_of_mem_tail mz,ok⟩)
    intro z mz
    rcases cover z mz with ok|mz
    · exact ⟨_,List.mem_cons_self,by simpa only [Has,visits,one] using ok⟩
    obtain ⟨i,hi,ok⟩ := done.covers z mz
    exact ⟨_,.tail _ hi,ok⟩

end CutUndo

end DCH.Unified.Merger.PhysMergerFinal.Finish
