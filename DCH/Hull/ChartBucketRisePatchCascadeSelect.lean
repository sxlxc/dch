module

public import DCH.Hull.ChartBucketRisePatchCascadeFlags
import Mathlib.Tactic

/-! Expose the branch taken by the parent machine and charge its arity to the child collection in the symbolic store. -/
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

def overflow : Local := .seq 62 Rise.divide (.seq 62 note (pairFlag.code 62))
def compact : Local := .seq 62 Up.fit (oneFlag.code 62)
def repair : Local := .branch Up.check overflow compact
def step : Local := .seq 62 (pull.code 62) repair
def loop : Local := .repeatWhile testStack 62 step

theorem select
    (ok : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (live : A⊆u.heap.keys) (positive : 0<degree c.exponent) :
    ∃v,Step c fb u v p a slot A st site_ low high d de ls cell rs ∧
      ((2*degree c.exponent≤st.arity ∧ Up.check.target u=some true ∧
        Rise.divide.Runs u v (Carry.work st.arity) (u.size+Carry.space st.arity)) ∨
       (st.arity<2*degree c.exponent ∧ Up.check.target u=some false ∧
        Up.fit.Runs u v (Carry.work st.arity) (u.size+Carry.space st.arity))) := by
  obtain ⟨v,go,done⟩ := step_runs ok live positive
  refine ⟨v,done,?_⟩
  have test := ok.cursor.test
  by_cases full : 2*degree c.exponent≤st.arity
  · rw [decide_eq_true full] at test
    obtain ⟨t,_,_,_,_,_,_,_,_,_,_,run,_⟩ := divide_runs ok live positive full
    have eq := PairPage.identical go (Routine.branch_runs (P:=Rise.divide) (Q:=Up.fit) test run)
    exact Or.inl ⟨full,test,eq.symm ▸ run⟩
  rw [decide_eq_false full] at test
  have room := Nat.lt_of_not_ge full
  obtain ⟨t,_,_,_,_,_,_,_,run,_⟩ := pack_runs ok room
  have eq := PairPage.identical go (Routine.branch_runs (P:=Rise.divide) (Q:=Up.fit) test run)
  exact Or.inr ⟨room,test,eq.symm ▸ run⟩

def fee (n : ℕ) := Carry.work n+100

theorem charged (j : ℕ)
    (ok : Prepared c fb u p a slot A marker_ (namedStore c c.page (height+1) parent)
      (namedFocus c c.page x (height+1) parent) low high d de ls cell rs)
    (tagged : (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).result=.two lhs rhs) :
    fee parent.2.arity+3+60000*Carry.cost c x first parent.1 (height+1)
        (Carry.child c x (height+1) parent)≤60000*Carry.cost c x first j (height+1+1) parent := by
  have extent := Carry.extent (namedStore c c.page (height+1) parent) (degree c.exponent)
    (namedFocus c c.page x (height+1) parent) (key c c.page (height+1) lhs) (key c c.page (height+1) rhs)
  rw [Carry.page_named tagged] at extent
  have length : (sequence (namedFocus c c.page x (height+1) parent) low high).length=parent.2.arity+1 :=
    ok.measure.1
  simp only [NavigationOverflow.sequence,List.length_append,List.length_cons] at length extent
  have delta := Carry.delta c x first j (height+1) parent
  unfold fee Carry.work
  omega


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
