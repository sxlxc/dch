module

public import DCH.Hull.ChartSlotOwnerPinCosts
import Mathlib.Tactic

/-! The selected block and priced call determine a real recursive deletion. The report, both index rewrites and the successor tree come from the same checked traversal. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open Kinetic.ChainTree JoinDelete BlockState

def revealed (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live) :=
  newlyVisible (removedLines v p live) ((removedLines v p live).erase p)

/-- The counters start at zero for each invocation. They include every
recursive replacement, tombstone cleanup and extractor action. -/
structure Traversed (v : Tagged hs hp j) (p : Point) (big : 256≤j) (live : p∈v.data.live)
    (before after : BlockState.Core rep) (result : TraversalState σ) : Prop where
  source : before∈(v.data.frame.epoch.head.blocks.get (Slot.target v p live)).block
  target : after∈((v.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target v p live)).block
  initial : UpperChain before.tree.store=UpperChain (removedLines v p live)
  run : CheckedRun.atForm op (markBit before.live p) before.form (CleanBlock.bare before.tree)
    p result (revealed v p live)
  tree : after.tree=result.tree
  index : after.index=(ChainTree.update before.index p true (revealed v p live)).ret
  links : after.threads=(Threaded.delete before.threads p true (revealed v p live)).ret
  work : result.mergerTime+result.mergerUnits+6*(revealed v p live).length+(localPatch v p live).time ≤
    (Journal.emitErase v p big live).primary

theorem traversal (v : Tagged hs hp j) (p : Point) (big live) (seen : Visible v p live) :
    ∃a b r,Traversed v p big live a b r := by
  let s := v.data.frame.epoch.head.blocks.get (Slot.target v p live)
  obtain ⟨_,_,_,_,a,ha,_⟩ := erasure_report hs s p (target_member v p live)
  have found : s.block=some a := ha
  have lines : s.lines=a.lines := by simp [BlockState.Store.lines,found]
  obtain ⟨b,hb,ran⟩ := (BlockState.eraseCall hs s p).property.evaluated a ha
    (lines ▸ target_member v p live)
  obtain ⟨r,hit,fresh,exec,tree,index,links,iff_,report,time⟩ := ran.eval
  have mem : p∈UpperChain a.lines := by rw [←lines];exact seen
  have yes := iff_.mpr mem
  subst hit
  have fresh_eq : fresh=revealed v p live := by
    unfold revealed;rw [report,←lines];rfl
  clear report
  subst fresh
  cases exec with
  | visible call =>
    refine ⟨a,b,r,ha,?_,?_,call,tree,index,links,?_⟩
    · rw [erased_target];exact hb
    · have root : UpperChain a.tree.store=UpperChain a.lines :=
        root_chain (CleanBlock.bare a.tree) a.live a.root
      rw [root,←lines];rfl
    · have work := visible_costs v p big live seen
      let L := revealed v p live
      change (BlockState.eraseCall hs s p).val.time+_≤_ at work
      rw [time] at work
      have cost : 6*L.length≤(Threaded.delete a.threads p true L).time := by
        obtain ⟨cell,pre,post,src,point⟩ := Threaded.tag_at a.threaded mem
        have picked := Threaded.focus_ok src a.threaded.ordered
        rw [point] at picked
        simp only [Threaded.delete,↓reduceIte,Threaded.splice,picked]
        omega
      unfold rawTime at work
      dsimp only [L] at cost
      omega

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
