module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutUndoBalance
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PreBridge
import Mathlib.Tactic

/-! All outside rows, including the current search nodes, dividers, caller, locators, caches, and incident records, survive cut writeback. -/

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
  {job : Start.Work root I J K G u b flip p xs h f src out} {bg : Basis job}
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

theorem Targets.limb (t : Targets job a₀ b₀ i) : ∃ d, i ∈ limbs job d := by
  obtain ⟨_,_,d,c,m,rfl⟩ := t
  exact ⟨_,limb_cut m List.mem_cons_self⟩

theorem Cleaned.outside (a : Cleaned job a₀ b₀ g k) (off : ¬Targets job a₀ b₀ i) :
    k.lookup i = g.lookup i := a.away (fun _ _ m => off m.1)

theorem Cleaned.watch {jobs : List DisjointCoreBack.Job} (a : Cleaned job a₀ b₀ finalHeap k)
    (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (m : Marked job.data (emitted events) f i) :
    k.lookup i = finalHeap.lookup i := by
  apply a.outside
  intro yes
  obtain ⟨d,md⟩ := yes.limb
  exact (WiredBatch.watch batch actual edit m).2.1 d md

theorem Cleaned.external (a : Cleaned job a₀ b₀ g k) (actual : Start.Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (off : i ∉ job.ext) :
    k.lookup i = g.lookup i := by
  apply a.outside
  intro yes
  obtain ⟨d,md⟩ := yes.limb
  exact off (Finmap.mem_keys.mp ((view_ext actual edit d).live md))

theorem Cleaned.external_basis {bg : Basis job} (a : Cleaned job a₀ b₀ g k)
    (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (off : i ∉ bg.ext) : k.lookup i = g.lookup i := by
  apply a.outside
  intro yes
  obtain ⟨d,md⟩ := yes.limb
  exact off (Finmap.mem_keys.mp (bg.limbs_in d actual edit md))

theorem Cleaned.lanes (a : Cleaned job a₀ b₀ g k) (actual : Start.Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (mv : v ∈ job.data.all) :
    k.lookup v.addr = g.lookup v.addr ∧ k.lookup v.cache = g.lookup v.cache := by
  obtain ⟨side,mem⟩ := side_of_all mv
  constructor
  · apply a.outside
    rintro ⟨_,_,d,c,mc,e⟩
    apply (locator_off (surviving_shadow actual edit d) mem (List.Subset.refl _)).1
    rw [←e];exact List.mem_flatMap.mpr ⟨_,mc,List.mem_cons_self⟩
  apply a.outside
  rintro ⟨_,_,d,c,mc,e⟩
  apply (locator_off (surviving_shadow actual edit d) mem (List.Subset.refl _)).2
  rw [←e];exact List.mem_flatMap.mpr ⟨_,mc,List.mem_cons_self⟩

theorem Cleaned.incident (a : Cleaned job a₀ b₀ g k) (actual : Start.Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (loc : Located job tab) (mv : v ∈ job.data.all) :
    k.lookup (tab v).addr = g.lookup (tab v).addr := by
  apply a.outside
  intro yes
  obtain ⟨d,md⟩ := yes.limb
  exact table_away actual edit loc md _ mv rfl

theorem Cleaned.header (a : Cleaned job a₀ b₀ g k) (actual : Start.Built job)
    (edit : PerturbedEdit I K b p xs J G flip) : k.lookup root = g.lookup root := by
  apply a.outside
  rintro ⟨_,_,d,c,mc,e⟩
  obtain ⟨_,deck,_⟩ := surviving_shadow actual edit d
  exact (List.nodup_cons.mp deck.unique).1 (List.mem_map.mpr ⟨_,mc,e⟩)

theorem Cleaned.content (a : Cleaned job a₀ b₀ g k) (mc : c ∈ surviving job d)
    (mi : i ∈ c.ids) (ne : i ≠ c.addr) :
    k.lookup i = g.lookup i := by
  apply a.outside
  rintro ⟨_,_,b',q,mq,e⟩
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have nd := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp live.graph.unique).2).1).2.1
  obtain rfl := Scrubbing.same_cut nd (Cut.both (retained_mem.mp mc).1)
    (Cut.both (retained_mem.mp mq).1) i mi (e ▸ List.mem_cons_self)
  exact ne e.symm

end CutUndo

end DCH.Unified.Merger.PhysMergerFinal.Finish
