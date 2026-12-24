module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Pack
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Support
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.QueueSpace
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Swept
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

structure Prepared (a : Enclosed w t) (r : Report) (regs : Register)
    (g : Heap) (rows : List SiteData) (n : ℕ) : Prop where
  result : ∃ prior v, Refreshed a r regs prior n ∧ Fixed.Swept a (Launch.arguments w r.heap prior)
    v prior rows ∧ v.heap = g

theorem Prepared.head (ok : Prepared a r regs g rows n) :
    regs (high 16) = front (rows.map SiteData.addr) := by
  obtain ⟨⟨_,_,old,next,_⟩⟩ := ok
  rw [next.addr, old.head]

theorem Prepared.region (ok : Prepared a r regs g rows n) :
    Region g (baseHeap w) (rows.flatMap SiteData.ids) ∧
    Working w g rows ∧ Contains w.ext (baseHeap w) ∧ Split (baseHeap w) w.o (w.ext ∪ f) := by
  obtain ⟨⟨prior,v,old,next,rfl⟩⟩ := ok
  obtain ⟨reg,keep,sep⟩ := old.region
  refine ⟨?_,next.work,keep,sep⟩
  rw [next.ids]
  refine ⟨reg.unique,reg.free,?_,?_⟩
  · intro i
    rw [←Finmap.mem_keys,next.keys]
    exact Finmap.mem_keys.trans (reg.domain i)
  intro i row rd
  rw [next.away i (fun m => reg.free i m (Finmap.mem_of_lookup_eq_some rd))]
  exact reg.keep _ _ rd

def initial (w : Work root I J K G u b flip p xs h f src out)
    (g : Heap) (rows : List SiteData) := enter (queue rows) (tree w g)

structure Conditions (w : Work root I J K G u b flip p xs h f src out) : Prop where
  keys : Keys w
  guards : Stamp.GuardedArchive w.x I K
  walls : Walls w

theorem Prepared.queueInput (ok : Prepared a r regs g rows n)
    (edit : PerturbedEdit I K b p xs J G flip) (c : Conditions w) :
    ∀ᶠ τ in levels, ∃ (ctx : Stage2Input τ (frontSource w.post)) (plans : List (Packet w τ)),
      ctx.rows = w.rows ∧ OpenOrder ctx.toEngineInput w.v w.y w.hist w.m w.gone ∧
      Aligned a g τ ctx.w.faces.part.live.bands plans ∧
      plans.flatMap Parcel.rows = rows ∧ w.sites.Forall₂ (Refresh.Origin w τ) plans ∧
      Mixed.Sweep.Input w.data b τ w.ext (baseHeap w) (initial w g rows) (plans.flatMap Parcel.items) [] := by
  obtain ⟨reg,work,_,split⟩ := ok.region
  obtain ⟨⟨prior,v,old,next,rfl⟩⟩ := ok
  filter_upwards [w.ordered,old.sites.packed v.heap c.keys,next.next,
    old.sites.support edit c.guards c.walls next.both] with τ ord pack now support
  obtain ⟨ctx,_,matchRows,_,_,_,order,_⟩ := ord
  obtain ⟨plans,eq,orig,al⟩ := pack ctx order rows now
  refine ⟨ctx,plans,matchRows,order,al,eq,orig,?_⟩
  let state := initial w v.heap rows
  have ready := Aligned.items (s:=state) al (support state _ plans now eq al)
  obtain ⟨core,sp,k⟩ := reg.split
  rw [split.eq] at sp
  obtain ⟨first,sep⟩ := sp.swap split.sep
  have site : sites (plans.flatMap Parcel.items) = rows := (Parcel.sites plans).trans eq
  obtain ⟨ptr,zero,blank⟩ := queue_regs rows
  exact Mixed.Sweep.input_of_patch (z:=tree w v.heap) (y:={queue rows with heap := core ∪ (w.ext ∪ f)})
    first ⟨rfl,sep⟩ (by rw [site];exact k) (by rw [site];exact work.nd)
    (by rw [site];exact work.work) (by rw [site];exact ptr) zero blank ready

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
