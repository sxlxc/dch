module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterFiled
import Mathlib.Tactic

/-! Each event is charged to a different growWrites level. -/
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

variable {requested : List ℕ} {new_ : ℕ→ℕ} {hd₂ : ℕ}

theorem events_cost (c : Config) (x : Leaf) (first j n : ℕ) (t : Tier n) :
    (growth c x first j n t).events.length≤Carry.cost c x first j n t := by
  induction n generalizing j with
  | zero =>
    simp only [growth,grow,Sentinels.Symbolic.growWrites,Sentinels.Symbolic.initial]
    split <;> simp
  | succ n ih =>
    let z := Carry.child c x n t
    let sub := growth c x first t.1 n z
    have enough : Carry.cost c x first t.1 n z+1≤Carry.cost c x first j (n+1) t := by
      unfold Carry.cost
      conv => rhs;unfold grow;rw [Sentinels.Symbolic.growWrites]
      let search := t.2.dir.seek (Sentinels.Symbolic.powers c.tag) (.key x.atom) []
      change _≤search.time+(grow c x first t.1 n z).time+(fixPage c x n t sub).time+21
      omega
    have length : sub.events.length+1≤Carry.cost c x first j (n+1) t :=
      le_trans (Nat.add_le_add_right (ih t.1 z) 1) enough
    rw [Carry.growth_succ,Carry.next]
    cases (fixPage c x n t sub).ret with
    | one => exact le_trans (Nat.le_succ _) length
    | two => exact length

def inPorts (hasRoot : Bool) (u : Split.Log.Mem) := if hasRoot then remember u else u

theorem register_runs {hasRoot : Bool}
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (old : Archive c own m epoch (frozen c m own) fb)
    (st_ : Origin c post m b own epoch)
    (ready : Enterable c post m b epoch fb x height nodeX u frame source after page ((inPorts hasRoot u).reg 58) hasRoot) :
    let es := logs c epoch x height nodeX
    ∃dst P b',(enter hasRoot).Runs (inPorts hasRoot u) dst (63*es.length+67) (u.size+4*es.length+4) ∧
      Filed c post P m b b' epoch fb x height nodeX u dst frame source after page hasRoot := by
  have addr : hasRoot=true → (inPorts hasRoot u).reg 45=.ptr (page epoch.tree.fresh) := by
    intro eq
    subst hasRoot
    obtain ⟨_,_,_,_,_,_,_,_,_,crowned⟩ := ready.outcome
    exact crowned.ptr
  have eq : (inPorts hasRoot u).heap=u.heap := by cases hasRoot <;> rfl
  have head : (inPorts hasRoot u).reg 57=u.reg 57 := by cases hasRoot <;> rfl
  have root : (inPorts hasRoot u).reg 45=u.reg 45 := by cases hasRoot <;> rfl
  have slots := (ready.slots_.move (mask_keep _ _)).move (mask_keep _ _)
  have det := ready.desk.valid
  have log := ready.old.raw.mono (mask_keep _ _)
  rw [←eq] at slots det log
  rw [←head] at log
  obtain ⟨dst,P,b',run,add,reg,pass,saved⟩ := enter_runs (u:=inPorts hasRoot u) det slots ready.unused log addr
  have sz : (inPorts hasRoot u).size=u.size := congrArg (fun h : Rows 6 => h.keys.card) eq
  rw [sz] at run
  rw [eq] at add
  rw [←saved] at ready
  exact ⟨dst,P,b',run,file state old st_ ready add (reg.trans root) (pass.trans head)⟩

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
