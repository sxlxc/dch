module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexPost
import Mathlib.Tactic

/-! Isolation and availability of both splice boundaries in the cleaned heap. -/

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
open HitBalance (edge)
variable {σ : Loc → Loc} {keep : Bool → List SiteData}

def Basis.segment (bg : Basis job) (ps : List Item) (sta change : List SiteData) (d : Bool) :
    DisjointCoreBack.Segment :=
  ⟨root,none,((bg.stock d).map SiteData.addr).head?,
    plainSide b d sta change ++ sideSites ps d,[]⟩

theorem Basis.post_key (bg : Basis job) {d} (m : i ∈ (bg.stock d).map SiteData.addr) :
    Legacy job.x root i ∧ i ∈ bg.ext :=
  ⟨(Indexing.post_key job (d:=d) (((bg.keep d).map _).subset m)).1,(bg.heads.1.path d).1.member m⟩

namespace Indexing
variable {left right : Word}

def Quiet (M : Layout) (plan : Plan) (f : Heap) (x : Data) (i : ℕ) :=
  ¬ M.mutable i ∧ ¬ Watch plan f i ∧ ¬ OnLane x i

end Indexing

namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
include batch actual edit w₀ e₀ run

variable {left right : Word} (clean : CutUndo.Cleaned job left right finalHeap k)
  (prep : Prepared (proposal job events div jobs pair w e' win))
  (pr : Projection job left right x σ)
  (loc : Located job tab)

include clean


theorem legacy_lookup (a : Legacy job.x root i) (mem : i ∈ bg.ext) (no : i ≠ root) :
    k.lookup i = bg.ext.lookup i := by
  obtain ⟨middle,bridge,keep,_⟩ := batch.withCuts_keep actual edit pair w₀ e₀ run
  obtain ⟨tmp,ids,drain,_,_,tab,table,ins⟩ := bridge.rows
  have loc := batch.located actual edit pair w₀ e₀ drain table
  have wireLive := batch.ext_in mem
  have off := a.limb actual edit loc no
  obtain ⟨ev,sep,hdr,_⟩ := batch.event_off (fun n => batch.off n mem)
  have eq : tmp.lookup i = pair.r.output.heap.lookup i :=
    (drain.keep _ ev sep).trans (batch.keep_ext w₀ e₀ mem)
  have st := pair.read_at_end (X:={i})
    (Finset.singleton_subset_iff.mpr (Finmap.mem_keys.mpr wireLive))
    (Finset.disjoint_singleton_left.mpr (fun m => off false
      (pair.left.writes_in (Finset.mem_union_left _ (Finset.mem_union_left _ m)))))
    (Finset.disjoint_singleton_left.mpr (fun m => off true
      (pair.right.writes_in (Finset.mem_union_left _ (Finset.mem_union_left _ m)))))
    i (by simp)
  have away {sd : Bool} (z : Choice job sd) : i ∉ z.cs.map Cut.addr := by
    intro m
    obtain ⟨c,mc,tag⟩ := List.mem_map.mp m
    exact off sd (tag ▸ limb_cut (z.inc mc) List.mem_cons_self)
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp mem
  have same := batch.inc _ _ ((batch.scrub.batch.away (away low_) (away high_)).trans lk)
  have saved := eq.trans (st.trans same)
  have old : middle.lookup i = some r := (ins.same _ (a.away actual edit loc)
    (Finmap.mem_of_lookup_eq_some saved) (by rw [proposal,reheader_sites];exact hdr)
    (fun _ mv => (a.index actual edit loc mv).2.2.2)).trans saved
  rw [lk,clean.outside (fun n => by obtain ⟨d,m⟩ := n.limb;exact off d m),
    keep _ (Finmap.mem_of_lookup_eq_some old) wireLive (off false) (off true),old]

include prep pr loc

theorem side_quiet {ss : List SiteData} (m : Side (select (bg.segment ps sta change d) ss) i) :
    i ∈ k ∧ Quiet (layout x (Indexing.mapped job σ tab))
      (proposal job events div jobs pair w e' win) f x i := by
  have facts : Legacy job.x root i ∧ i ∈ bg.ext ∧ i ∈ k := by
    by_cases e : i = root
    · subst i
      exact ⟨.inl rfl,Finmap.mem_keys.mp ((bg.limbs_in false actual edit)
        (Finset.mem_insert_self ..)),batch.root_live actual edit w₀ e₀ run clean⟩
    rcases m with rfl|n|n
    · exact (e rfl).elim
    · contradiction
    obtain ⟨old,mem⟩ := bg.post_key (d:=d) (List.mem_of_head? n)
    refine ⟨old,mem,?_⟩
    rw [Finmap.mem_iff,batch.legacy_lookup actual edit w₀ e₀ run clean old mem e]
    exact Finmap.mem_iff.mp mem
  obtain ⟨old,mem,live⟩ := facts
  obtain ⟨safe,off⟩ := old.clear actual edit loc pr
  refine ⟨live,safe,?_,off⟩
  intro n
  have mark : Marked job.data (emitted events) f i := prep.marked n
  rcases mark with (⟨d,hit⟩|hit)|hit
  · exact old.away actual edit loc d hit
  · exact (batch.event_off (fun n => batch.off n mem)).2.1 hit
  exact bg.disjoint _ mem hit

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
