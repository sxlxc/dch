module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TopCut
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteInstalled
import Mathlib.Tactic

/-! The owner installation preserves the root, and the paired renewals publish both surviving cut heads. -/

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

variable {beforeHeap : Heap} {ls rt : Tip.Register} {c : Cut} {z : Choice job d}
  {pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩}


open Indexing


namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
include batch actual edit

theorem prep_top (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩) :
    pair.r.output.heap.lookup root = bg.ext.lookup root := by
  obtain ⟨r,lk,_⟩ := bg.heads.2
  have away {d} (z : Choice job d) : root ∉ z.cs.map Cut.addr := by
    intro m
    obtain ⟨c,mc,e⟩ := List.mem_map.mp m
    exact (show Legacy job.x root root from .inl rfl).no_cut (z.inc mc) (e ▸ List.mem_cons_self)
  have read := batch.inc _ _ ((batch.scrub.batch.away (away low_) (away high_)).trans lk)
  have keep := pair.read_at_end
    (Finset.singleton_subset_iff.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read)))
    (Finset.disjoint_singleton_left.mpr (fun m => pair.left.root_off actual edit
      (Finset.mem_union_left _ (Finset.mem_union_left _ m))))
    (Finset.disjoint_singleton_left.mpr (fun m => pair.right.root_off actual edit
      (Finset.mem_union_left _ (Finset.mem_union_left _ m)))) root (by simp)
  exact keep.trans (read.trans lk.symm)

variable (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
  {left right : Word} (clean : CutUndo.Cleaned job left right finalHeap k)
include w₀ e₀ run clean

theorem top_after (lk : bg.ext.lookup root = some r) :
    k.lookup root = some (high_.updateRoot (low_.updateRoot r)) := by
  obtain ⟨middle,_,bridge,cut,renew⟩ := run.rows
  obtain ⟨s,t,z,sep,away⟩ := batch.duo actual edit w₀ e₀ pair bridge
  obtain ⟨u,left,right⟩ := z.results cut renew
  have wireLive := batch.ext_in (Finmap.mem_of_lookup_eq_some lk)
  have old := (batch.prep_top actual edit pair).trans lk
  have live := batch.protected_row actual edit pair w₀ e₀ bridge
    (Finmap.mem_of_lookup_eq_some old) (.inl ⟨false,Finset.mem_insert_self ..⟩)
  have l := pair.left.root_read actual edit left (live.trans old) (by
    intro hit
    rcases Finset.mem_union.mp hit with hit|hit
    · exact pair.left.root_off actual edit (Finset.mem_union_left _ (Finset.mem_union_right _ hit))
    exact sep _ (Finmap.mem_keys.mp hit) wireLive)
  rw [clean.header actual edit]
  apply pair.right.root_read actual edit right l
  intro hit
  rcases Finset.mem_union.mp hit with hit|hit
  · exact pair.right.root_off actual edit (Finset.mem_union_left _ (Finset.mem_union_right _ hit))
  exact away _ (Finmap.mem_keys.mp hit) (Finmap.mem_keys.mp (prep_grows pair.l (Finmap.mem_keys.mpr wireLive)))

theorem top_columns :
    ∃ r, k.lookup root = some r ∧ (∀ j, staticHead j → r j = headerRow job.x j) ∧
      r 6 = front ((low_.left ++ low_.right).map Cut.addr) ∧
      r 7 = front ((high_.left ++ high_.right).map Cut.addr) := by
  obtain ⟨r,lk,cols⟩ := original_top actual edit
  obtain ⟨_,l,le⟩ := (surviving_shadow actual edit false).head
  obtain ⟨_,u,ue⟩ := (surviving_shadow actual edit true).head
  cases Option.some.inj (l.symm.trans lk)
  cases Option.some.inj (u.symm.trans lk)
  obtain ⟨r',hd,same⟩ := bg.root_row r lk
  refine ⟨_,batch.top_after actual edit w₀ e₀ run clean hd,?_,?_,?_⟩
  · intro j m
    unfold staticHead at m
    rw [Choice.updateRoot_keep (by simp [cutHeadField];omega),
      Choice.updateRoot_keep (by simp [cutHeadField];omega)]
    exact (same j (by omega) (by omega)).trans (cols _ m)
  · exact (Choice.updateRoot_keep (by decide : (6 : Fin 10) ≠ cutHeadField true)).trans
      (Choice.updateRoot_head ((same 6 (by decide) (by decide)).trans le))
  apply Choice.updateRoot_head
  exact (Choice.updateRoot_keep (by decide : cutHeadField true ≠ cutHeadField false)).trans ((same 7 (by decide) (by decide)).trans ue)
end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
