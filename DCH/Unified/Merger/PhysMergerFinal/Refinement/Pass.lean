module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Input
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Marked
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Reports
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Queue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

open Launch (Report Board Snapshot StageWidth Register treeSlot helper Refreshed baseHeap)
open FrontWire (Source Load pair)
open Mixed.Sweep (Wide WideMem mid enter)
open GuardWindowBridge Schedule
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}

variable {r : Report} {regs : Register} {a : Enclosed w t} {prior rows : List SiteData}
  {g : Heap} {k limit : ℕ}

open Refresh (Aligned Parcel Packet Working Keys Walls)
open Launch (oldInner edited family)
open Mixed.Sweep (Item sites Input)
open TieBookWrapper (volume)
variable {v₀ : State} {plans : List (Packet w τ)}
open DisjointCoreBack
open Launch (oldInner edited family)
open GuardWindowBridge.Schedule (Event)
open Mixed.Sweep (resume)
open DisjointCoreTwoPhase (arg)
variable {outcome : WideMem} {j : ℕ}


abbrev windows (w : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  sharpWindows (oldInner w τ) (discretize (edited w τ) (family w τ))

def extras (w : Work root I J K G u b flip p xs h f src out) :=
  14+C_col_free*(1+(frontSource w.post).patch.rows.length)

structure Pass (a : Enclosed w t) (g : Heap) (rows : List SiteData) (τ : Params)
    (outcome : WideMem) (k : ℕ) where
  ctx : Stage2Input τ (frontSource w.post)
  frontRows : ctx.rows = w.rows
  plans : List (Packet w τ)
  order : OpenOrder ctx.toEngineInput w.v w.y w.hist w.m w.gone
  aligned : Aligned a g τ ctx.w.faces.part.live.bands plans
  records : plans.flatMap Parcel.rows = rows
  origins : w.sites.Forall₂ (Refresh.Origin w τ) plans
  result : State
  last : State
  left : Contact.Bank
  right : Contact.Bank
  bit : Word
  scratch : Opening.Mem
  output : outcome = mid scratch result last left right bit
  parked : List SiteData
  events : List Event
  tested : ℕ
  picked : ℕ
  cost : ℕ
  ids : List ℕ
  final : Heap
  paid : k ≤ extras w + cost + Forward.fullPrice xs.length picked
  pos : result.reg (port 0) = .nil
  empty : saved result (arg 9) = .nil
  head : saved result (Emit.source 3) = headE events
  history : Forward.History w.data b w.ext τ (windows w τ) (baseHeap w) (initial w g rows) []
    (plans.flatMap Parcel.items) result.heap result parked events tested picked cost
  ledger : Mixed.Ledger rows ⟨[],parked,tested,picked⟩ cost
  short : events.length ≤ 2*picked
  log : Contact.Log outcome.heap events
  release : Split result.heap w.o outcome.heap
  split : Split outcome.heap (Emit.eventHeap events) final
  region : Region final (w.ext ∪ f) (ids ++ parked.flatMap SiteData.ids ++ dividers events)

theorem Prepared.levels (ok : Prepared a r regs g rows n)
    (edit : PerturbedEdit I K b p xs J G flip) (legal : J.Legal) (c : Conditions w)
    (search : Bool → MergerBands.Update.Query)
    (room : g.keys.card + 24*itemRate*(volume I + xs.length) ≤ limit) :
    ∀ᶠ τ in PerturbCmp.levels, ∃ k outcome, (Forward.resume b).Runs (start w g rows) outcome k limit ∧
      Nonempty (Pass a g rows τ outcome k) := by
  filter_upwards [ok.queueInput edit c,Ribbon.front_scan_data w.post legal] with τ pre scan
  obtain ⟨ctx,plans,matchRows,order,al,eq,orig,init⟩ := pre
  obtain ⟨loc,path,data⟩ := scan
  have access : Ribbon.Locator w.data (!(!b)) τ loc := by
    rw [Bool.not_not];exact path
  have surf : Ribbon.Surface w.data b w.ext τ (edited w τ) (family w τ) := by
    have srf := data.clipped.1
    rw [Bool.not_not] at srf
    exact srf
  have pad : Padded (tree w g) (frontSource w.post).patch.rows w.q w.o := w.tree
  obtain ⟨sz,cost⟩ := Forward.space ctx al
  obtain ⟨scratch,v,last,l,d,ys,es,m,p,i,ids,final,go,_,ptr,nil,hd,hist,pay,num,log,release,split,region⟩ :=
    Forward.resumed (y:=queue rows) (v:=⟨fun _ => .nil,∅⟩)
      init data access search (windows w τ) pad ok.region.2.2.2.sep
      (Forward.ready surf al)
      ((Nat.add_le_add_left sz _).trans room)
  rw [Parcel.sites,eq] at pay
  exact ⟨_,_,go,⟨ctx,matchRows,plans,order,al,eq,orig,v,last,l,d,.nil,scratch,rfl,ys,es,m,p,i,ids,final,
    by specialize cost p; unfold extras;omega,ptr,nil,hd,hist,pay,num,log,release,split,region⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
