module

public import DCH.Hull.ChartBucketRisePatchStart
import Mathlib.Tactic

/-! Produce the parent's complete update layout in the protected heap alongside a fresh permanent marker. -/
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

variable {slice : Finset ℕ}


structure Seed (fb : Row) (tag : Point→ℕ) (h k : Rows 6) (A : Finset ℕ)
    (reg : ℕ) (a : Layout) (st : Sentinels.Symbolic.RecordKeys.Store ℕ) : Prop where
  state : Room (mask k A) fb tag reg a st
  terminal : ∀i,marker k a.descriptor=some (.ptr i) → i∉h.keys

theorem seed_pair (s : PairPage.Mem)
    (left : Bounds addr flags_ fb tag (Arena.project (mask s.heap A)) node₁)
    (right : Bounds addr flags_ fb tag (Arena.project (mask s.heap A)) node₂)
    (lo_ : s.reg 0=.ptr (addr node₁.data)) (hi_ : s.reg 1=.ptr (addr node₂.data)) (old : A⊆s.heap.keys)
    {time bound_} (call : PairPage.program.Runs s t time bound_)
    (ptr : t.reg 45=.ptr reg)
    (made : PairPage.Built addr flags_ fb tag node₁ node₂ s.heap t.heap reg a.descriptor a.header a.children
      a.ordinary a.history) :
    Seed fb tag s.heap t.heap A reg a (PairPage.pair (Patch.addressed addr node₁) (Patch.addressed addr node₂)) := by
  obtain ⟨fresh,enc⟩ := Patch.pair_cert s left right lo_ hi_ (NavigationSpliceRepack.projected (mask_keep s.heap A)) call ptr made
  obtain ⟨f,pin,A',page_,arity,held,apart,side_,lay⟩ := house (a:=a) made.created enc
  have live := held.covers side_
  rw [page_] at live
  have outside (i) (hi : i∈f.region∪A') :
      (Arena.project (F:=4) (mask t.heap A)).lookup i=(Arena.project t.heap).lookup i := by
    rw [mask_project]
    apply lookup_mask
    intro hit
    have mem := old hit
    rcases Finset.mem_insert.mp (live hi) with rfl|seen
    · exact fresh _ held.mark mem
    obtain ⟨cell,ord_,nav_,site,desc,hdr⟩ := made.apart _ mem
    simpa [Layout.mask,cell,ord_,nav_,site,desc,hdr] using List.mem_toFinset.mp seen
  have keep : Kept (Arena.project (F:=4) (mask s.heap A)) (Arena.project (mask t.heap A)) :=
    NavigationSpliceRepack.projected (hide made.keep A.toList)
  exact ⟨⟨f,pin,A',page_,arity,⟨held.desc,held.header,held.face.move
    (fun _ hit => outside _ (Finset.mem_union_left _ hit)),held.group,held.low,held.high⟩,side_,apart,
    lay.addressed.move (fun _ hit => outside _ (Finset.mem_union_right _ hit))
      (fun _ _ _ _ ref => (ref.mono keep).addressed)⟩,fresh⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
