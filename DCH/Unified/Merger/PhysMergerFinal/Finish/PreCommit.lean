module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PreBridge
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutKept
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Detach
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ShortenBoth
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Stationary
import Mathlib.Tactic

/-! Neither shortening a shortcut nor detaching a lowered pivot changes a node, divider or caller row. -/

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

namespace Stationary
open Shorten (nearField)
open SpineCore.Init.Ends
variable {st : Tip.Scratch} {n : ℕ}

theorem Tried.changes (step : Tried job d g st) :
    st.heap = g ∨ ∃ c ∈ surviving job b, ∃ x ∈ job.data.lane b,
      st.heap = updField (updField (g.insert (tip d c).cache (cutPointRow x.point))
        (some c.addr) (nearField d) (.ptr x.cache)) (some x.addr) 7 .nil := by
  exact .inl step.same

theorem Tried.framed (step : Tried job d g st) (off : i ∉ limbs job b) :
    st.heap.lookup i = g.lookup i := by
  rcases step.changes with same|⟨c,mc,x,mx,eq⟩
  · rw [same]
  have loc : x.addr ≠ i := by rintro rfl;exact off (limb_loc mx List.mem_cons_self)
  have cut : c.addr ≠ i := by rintro rfl;exact off (limb_cut mc List.mem_cons_self)
  have cache : i ≠ (tip d c).cache := by
    rintro rfl
    apply off
    apply limb_cut mc
    cases d <;> simp [Cut.ids,tip]
  rw [eq,updField_lookup_ne _ _ (mt Option.some.inj loc),
    updField_lookup_ne _ _ (mt Option.some.inj cut),Finmap.lookup_insert_of_ne _ cache]

theorem Tried.pre (step : Tried job d g st)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mem : i ∈ job.data.all.map Loc.addr) (read : Hull.Field g i 9 (.ptr n)) :
    Hull.Field st.heap i 9 (.ptr n) := by
  rcases step.changes with same|⟨c,mc,x,_,eq⟩
  · rwa [same]
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mem
  obtain ⟨sd,m⟩ := Ticket.locate mv
  have off (z) (mz : z ∈ c.ids) : v.addr ≠ z := by
    intro hit
    exact (locator_off (surviving_shadow actual edit b) m (List.Subset.refl _)).1
      (List.mem_flatMap.mpr ⟨_,mc,hit.symm ▸ mz⟩)
  rw [eq]
  apply Hull.Field.keep _ (.inr (by decide))
  apply Hull.Field.keep _ (.inl (off _ List.mem_cons_self))
  obtain ⟨_,rd,p⟩ := read
  exact ⟨_,(Finmap.lookup_insert_of_ne _ (off (tip d c).cache
    (by cases d <;> simp [Cut.ids,tip]))).trans rd,p⟩

end Stationary

theorem WiredBatch.after_tips (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (points : HullRead job win)
    (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (prep : Prepared (proposal job events div jobs pair w e' win))
    (done : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
    {left right : Tip.Scratch} {joined : Heap}
    (lo : Stationary.Tried job false joined left) (hi : Stationary.Tried job true left.heap right)
    (same : ∀ j, Watch (proposal job events div jobs pair w e' win) f j → joined.lookup j = finalHeap.lookup j)
    (pre : Hull.Field finalHeap win.pre 9 (.ptr (u p)) → Hull.Field joined win.pre 9 (.ptr (u p)))
    (keys : joined.keys = finalHeap.keys) :
    let plan := proposal job events div jobs pair w e' win
    (flip = true → Hull.Field right.heap win.pre 9 (.ptr (u p)) ∧ u p ∈ right.heap) ∧
    ∃ core, Tracks job.data (installed plan.jumps plan.jobs) core ∧
      ∃ more, Split (detached flip (u p) right.heap) core more ∧ Hull.Boxes f more plan.jobs := by
  intro plan
  obtain ⟨middle,bridge,kept,locs⟩ := a.withCuts_keep actual edit pair w₀ e₀ done
  constructor
  · intro fl
    constructor
    · apply hi.pre actual edit points.pre
      apply lo.pre actual edit points.pre
      apply pre
      obtain ⟨v,mv,m⟩ := List.mem_map.mp points.pre
      obtain ⟨_,rd,link⟩ := points.leading actual fl
      rw [←m] at rd ⊢
      obtain ⟨_,lk,eq⟩ := a.bridge_loc actual edit pair w₀ e₀ prep bridge mv _ rd
      obtain ⟨_,lk',eq'⟩ := (locs v mv).2 _ lk
      exact ⟨_,lk',(eq' 9 (by decide)).trans ((eq 9 (by decide)).trans link)⟩
    obtain ⟨v,mv,m⟩ := List.mem_map.mp (points.pivot_in actual fl)
    rw [←Finmap.mem_keys,hi.2.1,lo.2.1,keys,Finmap.mem_keys,←m]
    exact (locs v mv).1
  apply (a.preserve actual edit pair w₀ e₀ win).split prep bridge
  intro i hit live
  obtain ⟨wire',off,_⟩ := a.watch actual edit (prep.marked hit)
  have ne (fl : flip = true) : i ≠ u p := by
    obtain ⟨v,mv,m⟩ := List.mem_map.mp (points.pivot_in actual fl)
    obtain ⟨sd,n⟩ := Ticket.locate mv
    intro eq
    exact off sd (eq ▸ m ▸ limb_loc n List.mem_cons_self)
  exact (detached_off ne).trans ((hi.framed (off _)).trans ((lo.framed (off _)).trans
    ((same _ hit).trans (kept i live wire' (off _) (off _)))))

end DCH.Unified.Merger.PhysMergerFinal.Finish
