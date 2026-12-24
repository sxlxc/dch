module

public import DCH.Hull.ChartBucketRisePatchCascadeTail
import Mathlib.Tactic

/-! Fresh root IDs can be rebound after the split log is built. No lower split refers to the new root. -/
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

variable {changed_ remaining above : Finset ℕ}

open Merger.Physical.BridgeCode (set assign)
open HierarchySeekMachine (flagWord)
variable {n₀ : ℕ} {origin updated : Tier (n₀+1)} {finalTree : Tier (height+1)}

variable {final_ : Finset ℕ} {marker_ : ℕ}

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port
open Registry.Native (fresh fresh_free)

open NavigationPublishSplit (Published available)
open NavigationSpliceRepack (localized projectedCore hide projected no_alias)
open NavigationChildren (start)
open PageEditMachine (Ref)

variable {cut : Finset ℕ}

variable {N M : ℕ}

variable {stop dst' : Up.Wide}

variable {barrier slice : Finset ℕ}


namespace Cascade
variable {lhs rhs : Tier (height+1)} {de : ℕ}
open Carry (Args)
open NavigationOverflow (sequence newCells)
open NavigationRepairFocus (prior following)
local notation "Entries" => Sentinels.Symbolic.RecordKeys.Store ℕ


variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ}
variable {lo hi : ℕ} {sl sr : Entries} {other desc hdr : ℕ}

open Split.Log (Raw Region)
variable {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
    {tag : Point→ℕ}

def Avoid (first : ℕ) (es : List Sentinels.Symbolic.Event) :=
  ∀ev∈es,∀i∈[ev.old,ev.sibling,ev.parent],i≠first

theorem below_names
    (early : ∀i,c.active i → i<epoch.tree.fresh)
    (old : Layer c m own source epoch fb ids layout_ height nodeX) :
    Avoid epoch.tree.fresh (growth c x epoch.tree.fresh nodeX.1 height
      (Carry.child c x height nodeX)).events := by
  induction height with
  | zero =>
    simp only [growth,grow,Sentinels.Symbolic.growWrites,Sentinels.Symbolic.initial]
    split <;> simp [Avoid]
  | succ n ih =>
    have earlier := early _ old.active
    rw [Layer] at old
    let z := Carry.child c x (n+1) nodeX
    let b := growth c x epoch.tree.fresh z.1 n (Carry.child c x n z)
    have sub : Layer c m own source epoch fb ids layout_ n z :=
      (retrace (Sentinels.Symbolic.powers c.tag) x old.2.2.2 []).1
    have es := ih sub
    have small : z.1<epoch.tree.fresh := early _ sub.active
    have large : epoch.tree.fresh<b.fresh := later _ _ _ _ _ _
    rw [Carry.growth_succ,Carry.next]
    change Avoid _ (Sentinels.Symbolic.attach z.1 nodeX.1 b (fixPage c x n z b).ret).events
    cases (fixPage c x n z b).ret with
    | one => exact es
    | two l r =>
      intro ev mem i hit
      rcases List.mem_cons.mp mem with rfl|tail
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
        change i=z.1 ∨ i=b.fresh ∨ i=nodeX.1 at hit
        omega
      · exact es ev tail i hit

theorem root_names
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (result : (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX).result=.two lhs rhs) :
    lhs.1<epoch.tree.fresh ∧ epoch.tree.fresh<rhs.1 ∧
    ∃tail,(growth c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX).events=topEvent epoch.tree.fresh height lhs rhs::tail ∧
      Avoid epoch.tree.fresh tail := by
  have current := state.limit _ state.layers.active
  let b := growth c x epoch.tree.fresh nodeX.1 height (Carry.child c x height nodeX)
  have same := Carry.growth_succ c x epoch.tree.fresh epoch.tree.fresh height nodeX
  rw [same,Carry.next] at result ⊢
  cases eq : (fixPage c x height nodeX b).ret with
  | one =>
    rw [eq,Sentinels.Symbolic.attach] at result
    contradiction
  | two l r =>
    rw [eq,Sentinels.Symbolic.attach] at result
    obtain ⟨rfl,rfl⟩ := BTree.Growth.two.inj result
    exact ⟨current,later _ _ _ _ _ _,b.events,rfl,below_names state.limit state.layers⟩

theorem bind_root
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (result : (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX).result=.two lhs rhs)
    (raw : Raw page c.tag h fb w (.ptr (page epoch.tree.fresh)) (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX).events)
    (addr : ℕ) :
    Raw (Function.update page epoch.tree.fresh addr) c.tag h fb w (.ptr addr)
      (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX).events := by
  obtain ⟨left,right,tail,events,away⟩ := root_names state result
  rw [events] at raw ⊢
  obtain ⟨i,row,b,rfl,rd,lo,hi,_,link,cut,rest⟩ := raw
  refine ⟨i,row,b,rfl,rd,?_,?_,?_,link,cut,
    rest.remap (fun e he j hj => Function.update_of_ne (away e he j hj) _ _)⟩
  · change row 0=.ptr (Function.update page epoch.tree.fresh addr lhs.1)
    rw [Function.update_of_ne left.ne];exact lo
  · change row 1=.ptr (Function.update page epoch.tree.fresh addr rhs.1)
    rw [Function.update_of_ne right.ne'];exact hi
  · exact congrArg Word.ptr (Function.update_self epoch.tree.fresh addr page).symm


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
