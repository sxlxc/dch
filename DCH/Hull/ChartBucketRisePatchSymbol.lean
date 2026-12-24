module

public import DCH.Hull.ChartBucketRisePatchActivate
public import DCH.Hull.ChartBucketCarryPrice
import Mathlib.Tactic

/-! Identify the actual phase-one answer with the symbolic hierarchy’s upward batch. Its frame and publication charges are paid out of this same growWrites execution. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

open Patch (Shell Ports Mutation Foot Pin)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open Carry (location)
open scoped Classical

variable {f_ : Shell} {pin_ pin' : Ports} {A' R₀ : Finset ℕ} {stack : List Record}
    {ptr tail : Word} {base heap : Rows 4} {cursor : Word}
    {src_ : Item ℕ → Ports → ℕ → Prop} {slots : ℕ→ℕ} {elem : Item ℕ}

local notation "paths" => Seek.frames

variable {trash : List ℕ} {frame_ : Record}

open Carry (key growth grow fixPage cost)
variable {child_ : Tier (height+1)} {first : ℕ}


def updatedParent (c : Config) (x : Leaf) (height : ℕ) (parent : Tier (height+2)) (child_ : Tier (height+1)) :
    Tier (height+2) :=
  (parent.1,⟨parent.2.arity,(Sentinels.Symbolic.Page.close (Up.focus c x (height+1) parent).path
    (.tip (Sentinels.Symbolic.entry (height+1) child_))).ret⟩)

theorem growth_one (old : (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).result=
    .one child_) (j : ℕ) :
    let previous := growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)
    growth c x first j (height+2) parent=
      ⟨.one (updatedParent c x height parent child_),previous.events,previous.fresh⟩ := by
  dsimp only
  rw [Carry.growth_succ,Carry.next,fixPage,old]
  rfl

theorem answer_named (c : Config) (page : ℕ→ℕ) (x : Leaf) (height : ℕ)
    (parent : Tier (height+2)) (child_ : Tier (height+1)) :
    let e := key c page (height+1) child_
    let edit := parent.2.repair (degree c.exponent) (Up.focus c x (height+1) parent)
      (.one (Sentinels.Symbolic.entry (height+1) child_))
    answer c page x height parent e=
      ⟨.one (namedStore c page (height+1) (updatedParent c x height parent child_)),edit.time⟩ := by
  have named := Page.seek_named c.tag (location page (height+1)) x parent.2.dir []
  simp only [List.map_nil] at named
  have eq : ((namedStore c page (height+1) parent).dir.seek (Key.named c.tag x) []).ret.1=
      namedFocus c page x (height+1) parent := congrArg (fun u => u.ret.1) named
  dsimp only [answer]
  rw [eq]
  exact Sentinels.Symbolic.RecordKeys.Store.repair_named c.tag (location page (height+1)) (degree c.exponent)
    parent.2 (Up.focus c x (height+1) parent) (.one (Sentinels.Symbolic.entry (height+1) child_))

theorem answer_clock (old : (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).result=
    .one child_) (j : ℕ) (page : ℕ→ℕ) :
    40*Carry.cost c x first parent.1 (height+1) (Carry.child c x (height+1) parent)+
      costOne c page x height parent (key c page (height+1) child_)+8 ≤
      40*Carry.cost c x first j (height+2) parent := by
  have diff : Carry.cost c x first parent.1 (height+1) (Carry.child c x (height+1) parent)+
      (fixPage c x (height+1) parent (growth c x first parent.1 (height+1)
        (Carry.child c x (height+1) parent))).time+21 ≤ Carry.cost c x first j (height+2) parent := by
    unfold Carry.cost
    conv => rhs;unfold Carry.grow;rw [Sentinels.Symbolic.growWrites]
    let search := parent.2.dir.seek (Sentinels.Symbolic.powers c.tag) (.key x.atom) []
    change _ ≤ search.time+(Carry.grow c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).time+
      (fixPage c x (height+1) parent (growth c x first parent.1 (height+1)
        (Carry.child c x (height+1) parent))).time+21
    omega
  rw [fixPage,old] at diff
  rw [costOne,answer_named]
  dsimp only
  simp only [BTree.Growth.map] at diff
  omega

theorem PublishedOne.output
    (done : PublishedOne c P m fb u v trash stack page x height parent a f_ pin_ A slots base
      (key c page (height+1) child_)) :
    let t := updatedParent c x height parent child_
    ∃new_,Patch.Active id slots fb c.tag base (view v.heap trash) (namedStore c page (height+1) t).dir new_ f_ A ∧
      new_.node=pin_.node ∧ Houses (clean v.heap trash) a f_ new_ A := by
  obtain ⟨dir,new_,eq,active,root,housed⟩ := done.result
  rw [answer_named] at eq
  have field := congrArg (fun u => u.dir) (BTree.Growth.one.inj eq)
  exact ⟨new_,field ▸ active,root,housed⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
