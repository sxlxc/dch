module

public import DCH.Unified.Merger.GuardWindowBridge.Tail
public import DCH.Unified.Merger.GuardWindowBridge.Launch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

open Billing MergerCharges
def column : SymbolicBridgeSearch.SymSep → SymbolicCreate.SymX
  | .point p _ => .point p
  | .meet a b c d _ _ _ _ => .meet a b c d

structure Plan (I : Inputs) (side : Bool) (v : SpliceView) (L : List Point) where
  s : Mem
  edit : Dispatch.Edit I side v.old L
  damage : Damage
  pivot : damage.removed = v.old
  sites : List Removal.Site
  source : Front.Source s damage sites
  e : Update.Edit
  bs : List Cut.Boundary
  patch : Front.Patch e bs source.stop L
  same : bs.map Cut.Boundary.addr = sites.map Removal.Site.addr
  input : ∀ u, Front.locate.Runs s u 1140 s.size → Front.Removed s damage sites u →
    Front.Compatible u damage sites patch
  job : Dispatch.Job I (I.replace side v.old L) damage
  launch : Launch I side v L damage (Removal.tape damage sites) job.xs.reverse
  archive : Archive (I.side (!side)).toFinset (I.side side).toFinset
    ((I.replace side v.old L).side side).toFinset I job.moved
    ((job.xs.reverse.map Schedule.Event.slot).map job.label).toFinset
  output : Tail.Output job
  origin : Cut.Boundary → TaggedPoint
  columns : ∀ b ∈ bs, (origin b).pt.1 = b.x
  layout : ∀ t, Front.program.Runs (Banks.store s.reg patch.reg s.heap) t
    (Front.cost L.length) s.size → Front.Prepared s damage sites e bs t →
    Dispatch.Layout job sites t.heap

namespace Plan
variable {I : Inputs} {side : Bool} {v : SpliceView} {L : List Point}
    {d : Directory} {old : LocatorTable} (p : Plan I side v L)
local notation "J" => I.replace side v.old L

def cols : Columns := ⟨p.bs.map (fun b => .point (p.origin b)),p.e.patch.map Prod.snd,
  p.job.xs.map (fun e => column e.query.z)⟩

structure Inventory (p : Plan I side v L) : Prop where
  first : Indexed p.cols p.job.left p.output.x.spent
  second : Indexed p.cols p.job.right p.output.y.spent

theorem fit : Fits p.cols L.length := by
  let qs := p.job.xs.reverse.map (fun e => e.ticket [] e.slot .nil)
  have ev := p.job.labels.served (qs:=qs) (by unfold qs;rw [List.map_map];rfl)
  have size := ev.count p.edit.legal p.edit.edit p.edit.gp p.edit.gp' p.edit.dis p.edit.dis'
  have eq := congrArg List.length p.same
  simp only [List.length_map] at eq
  have len := p.source.short
  have cap := p.patch.length
  simp only [qs,List.length_map,List.length_reverse] at size
  constructor <;> simp only [cols,List.length_map] <;> omega

def ids := p.e.patch.map Prod.fst
def start := Banks.store (Banks.store p.s.reg p.patch.reg p.s.heap).reg p.job.args p.s.heap
def initial := Banks.store p.output.r (Wire.args p.start.reg p.output.first p.output.second) p.s.heap

def Ready (p : Plan I side v L) (d : Directory) (old : LocatorTable) :=
  ∀ (t : Store Front.Width 10) (w : Store ServedWidth 10) qs rs,
    Front.Prepared p.s p.damage p.sites p.e p.bs t →
    Dispatch.program.Runs p.start (Banks.store t.reg w.reg w.heap)
      (Dispatch.cost L.length rs) (p.s.size+4*L.length+64) →
    Dispatch.Done p.job qs rs w →
    Tail.Layout d old v.old p.ids p.output qs rs w

def remaining :=
  ((p.s.heap.keys \ ((Removal.picked p.damage p.sites).map Removal.Bridge.addr).toFinset) \
    (discarded p.e).toList.toFinset) \ p.e.retired.toFinset

/-- Count all rows surviving shortcut application, including the frame.
The saved commands, the patch and both spent blocks disappear. Only
the returned shortcuts, guards and report cells increase the total. -/
def Balance (h : Rows 10) (ads : List ℕ) :=
  h.keys.card + p.ids.length + (Removal.tape p.damage p.sites).length +
    p.output.x.spent.keys.card + p.output.y.spent.keys.card =
  p.remaining.card + Wire.retained p.output.first + Wire.retained p.output.second + ads.length

structure Execution (p : Plan I side v L) (d : Directory) (old : LocatorTable)
    (t : Store (16+Wire.Width) 10) (qs : List Queue.Ticket) (rs : List SearchResult)
    (next : LocatorTable) (ads : List ℕ) : Prop where
  stages : ∃ u w, Front.Prepared p.s p.damage p.sites p.e p.bs u ∧
    Dispatch.Done p.job qs rs w ∧ Tail.Renewed p.output w t
  result : Finish.Result d I (I.replace side v.old L) old t next ads
  reclaimed : p.Balance t.heap ads
  family : Nonempty (Family I side v L p.damage qs)

def price (rs : List SearchResult) := Billing.price L.length (I.report J).length
  p.ids.length rs p.output.first p.output.second
def peak := Billing.peak p.s.size L.length (I.report J).length p.output.first p.output.second

theorem execute (inventory : p.Inventory) (ready : p.Ready d old) :
    ∃ t qs rs next ads, Finish.program.Runs p.initial t (p.price rs) p.peak ∧
      p.Execution d old t qs rs next ads ∧ qs.length ≤ 2*L.length+12 := by
  obtain ⟨u,go,prep⟩ := Front.run p.source p.patch p.same p.input
  have size : Views.size p.job.left p.job.right ≤ 2*L.length+52 := by
    have := (inventory.first.sizes p.fit).1
    have := (inventory.second.sizes p.fit).1
    unfold Views.size;omega
  obtain ⟨w,qs,rs,run,done,count,dispatchCount⟩ := Dispatch.execute p.job p.edit go prep (p.layout u go prep) size
  have family := p.launch.bind done.records prep.saved.pairs
  have layout := ready u w qs rs prep run done
  obtain ⟨t,next,ads,full,result,both,tailCount⟩ := Tail.run p.output run done p.edit.edit layout
  refine ⟨t,qs,rs,next,ads,full,⟨⟨u,w,prep,done,both⟩,result,?_,⟨family⟩⟩,count⟩
  have eq : u.heap.keys = p.remaining := prep.inventory
  rw [eq,Views.size] at dispatchCount
  change t.heap.keys.card + p.ids.length +
    (p.output.x.spent.keys.card + p.job.left.guards.length) +
    (p.output.y.spent.keys.card + p.job.right.guards.length) = _ at tailCount
  unfold Balance
  omega

end Plan

end DCH.Unified.Merger.GuardWindowBridge
