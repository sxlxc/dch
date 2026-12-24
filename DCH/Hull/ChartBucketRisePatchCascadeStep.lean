module

public import DCH.Hull.ChartBucketRisePatchCascadeOutput
import Mathlib.Tactic

/-! Execute the arity branch on the restored parent, retaining the complete result of each physical repair. -/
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

structure Step (c : Config) (fb : Row) (u v : Split.Log.Mem) (p : ℕ)
    (a : Layout) (slot : ResidentFleet.Slot) (A : Finset ℕ)
    (st : Entries) (site_ : Carry.Focus) (low high : Element) (d de : ℕ)
    (ls : List Cell) (cell : Cell) (rs : List Cell) : Prop where
  kept : Preserves (a.kept p u.heap) v.heap
  saved : ∀i : Fin 63,49≤ i.val → v.reg i=u.reg i
  result : (st.arity<2*degree c.exponent ∧ ∃j ord nav side lo hi root,
      PackedParent c fb u v p a slot A st site_ low high d de ls cell rs j ord nav side lo hi root ∧
      Shield.Visible id (tokens a p u.heap A) fb c.tag v.heap p a.header (packed st site_ low high) A ∧
      Shield.Numeric v.heap a.descriptor A ∧ marker v.heap a.descriptor=marker u.heap a.descriptor ∧
      Tip fb c.tag (region v.heap A) a.descriptor (PageResidentMachine.item p (packed st site_ low high).dir)) ∨
    (2*degree c.exponent≤st.arity ∧ ∃sl sr j other desc hdr ord nav ord' nav',
      DividedParent c fb u v p a slot A st site_ low high d de ls cell rs sl sr j other desc hdr ord nav ord' nav' ∧
      Tip fb c.tag (region v.heap A) a.descriptor (PageResidentMachine.item p sl.dir) ∧
      Tip fb c.tag (region v.heap A) desc (PageResidentMachine.item other sr.dir))

theorem step_runs
    (ok : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (live : A⊆u.heap.keys) (positive : 0<degree c.exponent) :
    ∃v,fix.Runs u v (Carry.work st.arity+1) (u.size+Carry.space st.arity) ∧
      Step c fb u v p a slot A st site_ low high d de ls cell rs := by
  have test := ok.cursor.test
  by_cases full : 2*degree c.exponent≤st.arity
  · rw [decide_eq_true full] at test
    obtain ⟨v,sl,sr,j,q,e,hdr,ol,nl,or_,nr,run,made⟩ := divide_runs ok live positive full
    have call := Routine.branch_runs (P:=Rise.divide) (Q:=Up.fit) test run
    exact ⟨v,call.mono le_rfl (by omega),made.kept,untouched (K:=14) (R:=49) run,
      Or.inr ⟨full,sl,sr,j,q,e,hdr,ol,nl,or_,nr,made,made.tips ok live⟩⟩
  rw [decide_eq_false full] at test
  have room := Nat.lt_of_not_ge full
  obtain ⟨v,j,ol,nl,t,b,e,r,run,made⟩ := pack_runs ok room
  have call := Routine.branch_runs (P:=Rise.divide) (Q:=Up.fit) test run
  obtain ⟨visible,numeric,mark⟩ := pack_visible ok live run
  exact ⟨v,call.mono le_rfl (by omega),made.kept,fun i hi => untouched (K:=16) (R:=47) run i (by omega),
    Or.inl ⟨room,j,ol,nl,t,b,e,r,made,visible,numeric,mark,made.tip ok live run⟩⟩


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
