module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutUndoProgram
import Mathlib.Tactic

/-! Execute the saved shortcut edits, with two extra exclusion words for any retirements since the front pass. -/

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


variable {P Q : Predicate} {j : Fin 10} {addr : ℕ} {site key : Reg} {wrd : Word}
  {js : List (Fin 10)} {a₀ b₀ : Word} {hi_ : Bool}


variable {act : Act} {ops : List Act}

def Targets (job : Work root I J K G u b flip p xs h f src out) (west east : Word) (i : ℕ) :=
  Word.ptr i ≠ west ∧ Word.ptr i ≠ east ∧ ∃ d, ∃ c ∈ surviving job d, c.addr = i

def Marks (job : Work root I J K G u b flip p xs h f src out) (i : ℕ) (w : Word) :=
  ∃ z ∈ job.rows.map Prod.snd, w = .ptr z.addr ∧ ∃ high, route z high = some i

def Cleaned (job : Work root I J K G u b flip p xs h f src out) (west east : Word)
    (g k : Heap) := Edits g k (fun i j w => Targets job west east i ∧ j ∈ siteFields true ∧ Marks job i w)

theorem route_source (job : Work root I J K G u b flip p xs h f src out)
    (mz : z' ∈ job.rows.map Prod.snd) (tag : route z' hi_ = some i) :
    ∃ d, ∃ c ∈ job.x.cuts d, c.addr = i := by
  obtain ⟨l,m,hit⟩ := Option.bind_eq_some_iff.mp tag
  have bd : (z'.endAt hi_).stored job.x job.t.heap := by
    cases hi_
    · exact (job.post.closed _ mz).lo
    exact (job.post.closed _ mz).hi
  rcases (bd.2.2 l m).2.2.2.1 with ⟨no,_⟩|⟨c,mem,key,_⟩
  · rw [no] at hit;contradiction
  have eq := Option.some.inj (key.symm.trans hit)
  exact (List.mem_append.mp mem).elim (fun a => ⟨false,_,a,eq⟩) (fun a => ⟨true,_,a,eq⟩)

theorem suppress_slot (r : Regs) (l t : Word) (j : Fin 24) (k : Fin 3) :
    suppress r l t (slot j k) = r (slot j k) := by
  simp [suppress,(aside j k (show (2 : Reg).val < 8 by decide)).symm,
    (aside j k (show (1 : Reg).val < 8 by decide)).symm]

theorem Saved.fetch (a : Saved job reg) (yes : enabled (suppress reg a₀ b₀) act) :
    ∃ i, Targets job a₀ b₀ i ∧ suppress reg a₀ b₀ (dest act) = .ptr i ∧
      Marks job i (suppress reg a₀ b₀ (sender act)) := by
  rcases act with ⟨j,d⟩
  have zero : suppress reg a₀ b₀ 0 = .nil := a.nil
  have other : suppress reg a₀ b₀ 7 = skip job := a.gate
  simp only [enabled,zero,other,dest,visits,suppress_slot] at yes
  rcases a.data.source j (by simp) with empty|⟨z,mz,tag⟩
  · exact (yes.1 (empty d)).elim
  obtain ⟨ptr,q⟩ := tag
  change reg (visits j d) ≠ .nil ∧ reg (visits j d) ≠ skip job ∧
    reg (visits j d) ≠ a₀ ∧ reg (visits j d) ≠ b₀ at yes
  rw [q] at yes
  cases eq : route z d with
  | none => rw [eq] at yes;exact (yes.1 rfl).elim
  | some i =>
    obtain ⟨t,c,mc,rfl⟩ := route_source job mz eq
    rw [eq] at yes
    refine ⟨_,⟨yes.2.2.1,yes.2.2.2,t,c,(a.test mc).mp yes.2.1.symm,rfl⟩,?_,z,mz,?_,d,eq⟩
    · simp only [dest,visits,suppress_slot]
      exact (q d).trans (by rw [eq];rfl)
    simpa only [sender,suppress_slot] using ptr

theorem Saved.mask (a : Saved job reg) :
    pending (suppress reg a₀ b₀) commands i j wrd ↔
    Targets job a₀ b₀ i ∧ j ∈ siteFields true ∧ Marks job i wrd := by
  constructor
  · rintro ⟨act,_,yes,eq,slot,rfl⟩
    obtain ⟨u,targets,ptr,marks⟩ := a.fetch yes
    cases Word.ptr.inj (ptr.symm.trans eq)
    exact ⟨targets,slot,marks⟩
  rintro ⟨⟨left,right,d,c,mc,rfl⟩,slot,z,mz,rfl,high,entry⟩
  obtain ⟨ix,_,tag,q⟩ := a.data.covers z mz
  let r := suppress reg a₀ b₀
  have ptr : r (dest (ix,high)) = .ptr c.addr := by
    simp only [r,dest,visits,suppress_slot]
    exact (q high).trans (by rw [entry];rfl)
  refine ⟨(ix,high),all_commands _,?_,ptr,slot,?_⟩
  · change r (dest (ix,high)) ≠ r 0 ∧ r (dest (ix,high)) ≠ r 7 ∧
      r (dest (ix,high)) ≠ r 1 ∧ r (dest (ix,high)) ≠ r 2
    rw [ptr,show r 0 = .nil from a.nil,show r 7 = skip job from a.gate]
    exact ⟨by intro h;contradiction,((a.test (retained_mem.mp mc).1).mpr mc).symm,left,right⟩
  simpa only [sender,suppress_slot] using tag.symm

theorem scrub_runs (a : Saved job reg) (left right : Word)
    (live : ∀ i, Targets job left right i → i ∈ g) :
    ∃ n, scrub.Runs ⟨suppress reg left right,g⟩ n scrubCost g.keys.card ∧
      ReadsAs (suppress reg left right) n.reg ∧ Cleaned job left right g n.heap := by
  have ok (act : Act) (_ : act ∈ commands) : ready (suppress reg left right) g act := by
    intro yes
    obtain ⟨i,target,ptr,_⟩ := a.fetch yes
    exact ⟨_,live _ target,ptr⟩
  have nil : suppress reg left right 0 = .nil := a.nil
  obtain ⟨n,run,kept,rows⟩ := applyAll_runs (m:=⟨_,g⟩) nil (fun _ _ => rfl) ok
  exact ⟨_,run.mono (by decide) le_rfl,kept,rows.congr (fun _ _ _ => a.mask)⟩

end CutUndo

end DCH.Unified.Merger.PhysMergerFinal.Finish
