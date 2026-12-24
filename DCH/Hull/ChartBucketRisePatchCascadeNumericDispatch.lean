module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericPins
public import DCH.Hull.ChartBucketRisePatchCascadeSelect
import Mathlib.Tactic

/-! Recover the reusable pages of either physical ancestor arm using the exact popped frame and child wires. -/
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
  {cell : Cell} {depth : ℕ} {sl sr : Entries} {other_ desc hdr : ℕ} {ol nl or_ nr : List ℕ}
open Numeric (Duplex)

def StandingOutput (c : Config) (fb : Row) (u v : Split.Log.Mem) (p : ℕ)
    (a : Layout) (slot : ResidentFleet.Slot) (A : Finset ℕ)
    (st : Entries) (site_ : Carry.Focus) (low high : Element) (d de : ℕ)
    (ls : List Cell) (cell : Cell) (rs : List Cell) : Prop :=
  (st.arity<2*degree c.exponent ∧ ∃j ord nav side lo hi root,
    PackedParent c fb u v p a slot A st site_ low high d de ls cell rs j ord nav side lo hi root ∧
    Duplex v.heap fb c.tag p (layoutAfter a ls cell rs d de j ord nav) (packed st site_ low high)) ∨
  (2*degree c.exponent≤st.arity ∧ ∃sl sr j other desc hdr ol nl or_ nr,
    DividedParent c fb u v p a slot A st site_ low high d de ls cell rs sl sr j other desc hdr ol nl or_ nr ∧
    let cs := newCells ls cell rs d de j
    Duplex v.heap fb c.tag p (rebuilt a a.descriptor a.header ol nl (cs.take (degree c.exponent))) sl ∧
      Duplex v.heap fb c.tag other (rebuilt a desc hdr or_ nr (cs.drop (degree c.exponent))) sr)

theorem Step.standing
    (ok : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (live : A⊆u.heap.keys) (positive : 0<degree c.exponent)
    (done : Step c fb u v p a slot A st site_ low high d de ls cell rs)
    (actual : (2*degree c.exponent≤st.arity ∧ Up.check.target u=some true ∧
        Rise.divide.Runs u v (Carry.work st.arity) (u.size+Carry.space st.arity)) ∨
       (st.arity<2*degree c.exponent ∧ Up.check.target u=some false ∧
        Up.fit.Runs u v (Carry.work st.arity) (u.size+Carry.space st.arity)))
    (pins : ∀j,Numeric.Pointers (Arena.project v.heap) (newCells ls cell rs d de j)
      (sequence site_ low high)) :
    StandingOutput c fb u v p a slot A st site_ low high d de ls cell rs := by
  rcases done.result with ⟨room,j,ord,nav,side,lo,hi,root,made,_⟩ |
    ⟨full,sl,sr,j,q,e,hdr,ol,nl,or_,nr,made,_⟩
  · obtain ⟨_,_,run⟩ := actual.resolve_left (fun bad => Nat.not_lt_of_ge bad.1 room)
    exact Or.inl ⟨room,j,ord,nav,side,lo,hi,root,made,made.duplex ok run (pins _)⟩
  · obtain ⟨_,_,run⟩ := actual.resolve_right (fun bad => Nat.not_lt_of_ge full bad.1)
    exact Or.inr ⟨full,sl,sr,j,q,e,hdr,ol,nl,or_,nr,made,
      made.duplex ok live positive full run (pins _)⟩

set_option maxRecDepth 4096 in
theorem parent_output
    (data : Data c m h source fb first height parent a)
    (desc : Held (Arena.project h) (c.page (Carry.child c x (height+1) parent).1) 3 (.ptr d))
    (panel : Backed c m fb h x height parent a f_ pin_ A src_ changed_ remaining above barrier)
    (keep : Preserves (mask h changed_) (clean u.heap trash))
    (offer : Deferred c fb x first parent.1 height (Carry.child c x (height+1) parent) lhs rhs page
      (remaining∪excluded c m barrier) trash (Carry.frame c x (height+1) parent::stack) u d de)
    (pins : ReturnPins c page u height lhs rhs d de)
    (same : src.heap=u.heap)
    (ok : Prepared c fb src (c.page parent.1) a (m (c.page parent.1)) cut marker_
      (namedStore c c.page (height+1) parent) (namedFocus c c.page x (height+1) parent)
      (key c page (height+1) lhs) (key c page (height+1) rhs) d de ls cell rs)
    (live : cut⊆src.heap.keys) (positive : 0<degree c.exponent) :
    let p := c.page parent.1
    let st := namedStore c c.page (height+1) parent
    let f := namedFocus c c.page x (height+1) parent
    let low := key c page (height+1) lhs
    let high := key c page (height+1) rhs
    ∃v,Step c fb src v p a (m p) cut st f low high d de ls cell rs ∧
      StandingOutput c fb src v p a (m p) cut st f low high d de ls cell rs ∧
      ((2*degree c.exponent≤st.arity ∧ Up.check.target src=some true ∧
        Rise.divide.Runs src v (Carry.work st.arity) (src.size+Carry.space st.arity)) ∨
       (st.arity<2*degree c.exponent ∧ Up.check.target src=some false ∧
        Up.fit.Runs src v (Carry.work st.arity) (src.size+Carry.space st.arity))) := by
  obtain ⟨v,done,actual⟩ := select ok live positive
  have stay := done.kept
  rw [same] at stay
  have links := parent_links data desc panel keep offer pins ok.children ok.first_ stay
  exact ⟨v,done,done.standing ok live positive actual links,actual⟩

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
