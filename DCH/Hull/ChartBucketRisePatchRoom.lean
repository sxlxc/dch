module

public import DCH.Hull.ChartBucketRisePatchRelabel
import Mathlib.Tactic

/-! Record the repeatable parent layout using literal child addresses. Both the native creation routine and the return from an edited child establish it. -/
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

open Patch (Plate sideArea Encased Face)
open NavigationRetirement (Owned)
open NavigationSpliceRepack (projected)
variable {α : Type} {addr flags_ : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image : Incremental.ResidentBase.Image} {reg : ℕ}

variable {s₀ : Sentinels.Symbolic.RecordKeys.Store ℕ} {node₁ node₂ : Item α}

def Room (h : Rows 6) (fb : Row) (tag : Point→ℕ) (reg : ℕ) (a : Layout)
    (st : Sentinels.Symbolic.RecordKeys.Store ℕ) :=
  ∃f p A,f.page=reg ∧ f.arity=st.arity ∧ Houses h a f p A ∧ f.side∈a.history ∧ Disjoint f.region A ∧
    Foot id (Pin id (Carry.slot (Arena.project h)) fb tag (Arena.project h)) (Arena.project h) st.dir p A

theorem Room.mono (old : Room h fb tag reg a s₀) (keep : Kept (Arena.project h) (Arena.project k)) :
    Room k fb tag reg a s₀ := by
  obtain ⟨f,p,A,page_,arity,held,side_,apart,lay⟩ := old
  have same (i) (live : i∈(Arena.project (F:=4) h).keys) :
      (Arena.project (F:=4) k).lookup i=(Arena.project h).lookup i := by
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp live
    exact (keep _ _ rd).trans rd.symm
  exact ⟨f,p,A,page_,arity,⟨held.desc,held.header,held.face.move (fun _ hi => same _ (held.face.live hi)),
    held.group,held.low,held.high⟩,side_,apart,lay.move (fun _ hi => same _ (lay.live hi))
      (fun _ _ _ _ h => (h.mono keep).addressed)⟩

theorem room_created
    (pub : NavigationPublishSplit.Published addr flags_ fb tag h reg a.descriptor a.header image n
      a.ordinary a.history st w)
    (enc : Encased addr flags_ fb tag base h a.header st)
    (kept : Kept base (Arena.project h)) :
    Room h fb tag reg a ⟨st.arity,Patch.mapped addr st.dir⟩ := by
  obtain ⟨f,p,A,page_,arity,held,apart,side_,lay⟩ := house pub enc
  exact ⟨f,p,A,page_,arity,held,side_,apart,
    lay.addressed.move (fun _ _ => rfl) (fun _ _ _ _ pin => (pin.mono kept).addressed)⟩

theorem room_returned
    (done : PublishedOne c P m fb u v trash stack page x height parent a f_ pin_ A slots base
      (key c page (height+1) child_))
    (side_ : f_.side∈a.history) (arity : f_.arity=parent.2.arity) (reg_ : f_.page=page parent.1) :
    Room (clean v.heap trash) fb c.tag (page parent.1) a
      (namedStore c page (height+1) (updatedParent c x height parent child_)) := by
  obtain ⟨new_,active,_,held⟩ := done.output
  exact ⟨f_,new_,A,reg_,arity,held,side_,active.apart,
    active.local_.move (fun _ _ => rfl) (fun _ _ _ _ pin => pin_lift pin active.kept)⟩

theorem room_pair (s : PairPage.Mem)
    (left : Bounds addr flags_ fb tag base node₁) (right : Bounds addr flags_ fb tag base node₂)
    (lo_ : s.reg 0=.ptr (addr node₁.data)) (hi_ : s.reg 1=.ptr (addr node₂.data))
    (keep : Kept base (Arena.project s.heap))
    {time bound_} (call : PairPage.program.Runs s t time bound_)
    (ptr : t.reg 45=.ptr reg)
    (made : PairPage.Built addr flags_ fb tag node₁ node₂ s.heap t.heap reg a.descriptor a.header cs
      a.ordinary a.history) :
    Room t.heap fb tag reg a (PairPage.pair (Patch.addressed addr node₁) (Patch.addressed addr node₂)) := by
  have formed := Patch.plate_pair s left right lo_ hi_ keep call ptr made
  have live : Kept base (Arena.project t.heap) :=
    fun i row rd => NavigationSpliceRepack.projected made.keep i row (keep _ _ rd)
  exact room_created made.created formed live

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
