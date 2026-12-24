module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveAppend
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossingBack
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexChain
import Mathlib.Tactic

/-! Fresh archives are doubly linked after the plain and paired runs are joined. -/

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


open ArchivePath (Both)
namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
include batch actual edit

theorem reverse_part {suffix : FreshSites l} (pair : Pair west east ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b d sta change wire suffix)
    (old : Walk archive 0 ((plainSide b d sta change).map SiteData.addr).reverse) :
    Walk pair.r.output.heap 0 suffix.plain.reverse ∧
    Walk pair.r.output.heap 0 suffix.crossing.reverse := by
  rw [w₀.plain,w₀.crossing]
  constructor
  · apply old.move
    intro i m row lk
    have inv := batch.after_.inventory
    have rd : wire.heap.lookup i = some row := (swapSplit inv.split).read
      (TieBookWrapper.rightRead inv.disjoint ((swapSplit batch.after_.eventFrame).read
        (TieBookWrapper.leftRead lk)))
    exact ⟨_,(batch.rows actual edit pair (aux_in (.inl (Finmap.mem_of_lookup_eq_some lk)))).trans rd,rfl⟩
  apply (crossingBack batch.input batch.run batch.after_ d).move
  intro i m row lk
  exact ⟨_,(batch.rows actual edit pair (aux_in (.inr (batch.crossing (List.mem_reverse.mp m))))).trans lk,rfl⟩

theorem reverses (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (sep : List.Disjoint (l.fresh.map SiteData.addr) (r'.fresh.map SiteData.addr))
    (old : ∀ d, Walk archive 0 ((plainSide b d sta change).map SiteData.addr).reverse) :
    Walk (siteLinkHeap w e' pair.r.output.heap) 0 (l.fresh.map SiteData.addr).reverse ∧
    Walk (siteLinkHeap w e' pair.r.output.heap) 0 (r'.fresh.map SiteData.addr).reverse := by
  obtain ⟨a,c⟩ := batch.reverse_part actual edit pair w₀ (old _)
  obtain ⟨u,v⟩ := batch.reverse_part actual edit pair e₀ (old _)
  rw [← w.order,← e'.order] at sep ⊢
  have keep {i} (m : i ∈ e'.plain ++ e'.crossing) :
      (w.link pair.r.output.heap).lookup i = pair.r.output.heap.lookup i :=
    link_same (fun n => sep (List.mem_append_left _ n) m) (fun n => sep (List.mem_append_right _ n) m)
  constructor
  · apply (Previous.back_link a c w.distinct).move
    intro i m row lk
    have ne := sep (List.mem_reverse.mp m)
    exact ⟨_,(link_same (s:=e') (fun n => ne (List.mem_append_left _ n))
      (fun n => ne (List.mem_append_right _ n))).trans lk,rfl⟩
  apply Previous.back_link (nd:=e'.distinct)
  · exact u.move fun _ m _ lk => ⟨_,(keep (List.mem_append_left _ (List.mem_reverse.mp m))).trans lk,rfl⟩
  exact v.move fun _ m _ lk => ⟨_,(keep (List.mem_append_right _ (List.mem_reverse.mp m))).trans lk,rfl⟩

variable {ids : List ℕ} {tags : DisjointCoreCreate.Relabel.Links}
  {westSite : FreshSites (bg.segment ps sta change false)}
  {eastSite : FreshSites (bg.segment ps sta change true)}
  (w₀ : Fresh archive ps b false sta change wire westSite)
  (e₀ : Fresh archive ps b true sta change wire eastSite)

include w₀ e₀
theorem chainBoth {left right : Word} (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩)
    (fc : Indexing.Forecast job left right plan ps sta change ids x tags bg)
    (old : ∀ d, Walk archive 0 ((plainSide b d sta change).map SiteData.addr).reverse) :
    ∀ d, Both (siteLinkHeap westSite eastSite pair.r.output.heap)
      ((prefixRows plan ids ps sta change b tags d).map SiteData.addr) := by
  have dis : List.Disjoint
      ((prefixRows plan ids ps sta change b tags false).map SiteData.addr)
      ((prefixRows plan ids ps sta change b tags true).map SiteData.addr) :=
    fun {i} m n => fc.disjoint i ((address_list _).subset n) ((address_list _).subset m)
  rw [(prefix_refers job plan ids ps sta change tags false bg).addresses,
    (prefix_refers job plan ids ps sta change tags true bg).addresses] at dis
  obtain ⟨lo,hi⟩ := batch.reverses actual edit pair w₀ e₀ dis old
  intro d
  refine ⟨batch.chain actual edit w₀ e₀ pair fc d,?_⟩
  rw [(prefix_refers job plan ids ps sta change tags d bg).addresses]
  cases d
  · exact lo
  exact hi
end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
