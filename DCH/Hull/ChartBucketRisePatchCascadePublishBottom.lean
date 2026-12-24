module

public import DCH.Hull.ChartBucketRisePatchCascadePublishRegistered
public import DCH.Hull.ChartBucketRisePatchCascadePublishRename
import Mathlib.Tactic

/-! Relate a bottom page on the execution heap to its presented directory after registration. -/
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


namespace Publish
open Sentinels.Symbolic (nodes powers self writeRoots publish)
open SymbolicPath (cache_map contexts well_map cluster cluster_middle)
variable {n : ℕ} {t : Tier n} {v₀ : Tier (n+1)}
  {G H : Tier n → Prop} {g₀ g₁ : ℕ→Sentinels.Symbolic.Site}
  {gr : Carry.Results n} {rows : List ℕ}
  {shelf : Sentinels.Symbolic.Store (Tier n)}

variable {batch : Sentinels.Symbolic.Batch n} {wr : List Sentinels.Symbolic.Site}
    {fresh_ addr : ℕ} {valid : List ℕ}

variable {hasRoot : Bool} {requested : List ℕ} {marks : ℕ→ℕ}

theorem Transfer.admitted
    (add : Admissions epoch page post b h requested P b' k)
    (links : ∀i,P.active i → LinkedHead P (mask k frame.keys) i) :
    Transfer post P (mask h frame.keys) (mask k frame.keys) := by
  refine ⟨⟨add.same_tag,fun _ old => ⟨(add.active _).mpr (Or.inr old),add.previous _ old⟩⟩,
    add.project _,fun i old _ => (links _ ((add.active _).mpr (Or.inr old))).2⟩

theorem Transfer.present {t : Parent}
    (ln : Transfer c P h k)
    (view_ : Screen (Locate.addr c 0) f fb c.tag (Arena.project h) (P.page t.1) (store c t))
    (kids : Children c h fb t f)
    (back : Back P k t.1)
    (active : P.active t.1)
    (hdr : Held (Arena.project k) (P.page t.1) 1 (.ptr (b (P.page t.1)).header)) :
    (∃w,Display P b k fb 1 t w) ∧ ReadyRoot P k fb 0 t := by
  obtain ⟨rt,side,low,high,header,⟨_,read,ptr⟩,field,edge,raw,nav⟩ := (view_.more ln.kept).view_
  obtain ⟨page,rd,arg⟩ := back
  obtain rfl := Option.some.inj (read.symm.trans (LeafPage.data rd))
  obtain rfl := Word.ptr.inj (Carry.field_unique field hdr)
  have same : store P t=store c t := by simp only [store,tree,ln.tag]
  have ids (e) (he : e∈PageCollectMachine.items (store c t).dir) :
      Locate.addr P 0 e.data=Locate.addr c 0 e.data := by
    obtain ⟨y,rfl,res⟩ := kids e he
    exact (ln.prior _ res.live).2
  refine ⟨⟨_,display_root (f:=f) (side:=side) (left_:=low) (right_:=high) ?_ active hdr⟩,?_⟩
  · refine ⟨?_,?_,edge,?_⟩
    · rw [same]
      exact ⟨page,rt,rd,ptr,arg,ordinary_names ids raw⟩
    · rw [same,ln.tag]
      exact side_names ids nav
    · rw [same]
      intro e he
      obtain ⟨y,eq,res⟩ := kids _ he
      exact ⟨y,eq.trans (by simp only [PairPage.item,PairPage.name,ln.tag]),ln.seat res⟩
  · have bound := (view_.more ln.kept).bound
    rw [show store c t=namedSide c t.2 from rfl,namedSide,Carry.datum_eq] at bound
    unfold ReadyRoot
    rw [Carry.key_node,Carry.datum,ln.tag]
    exact bound


structure Bottom (post P : Config) (heap : Rows 6) (forbidden : Finset ℕ)
    (fb : Row) (z : Parent) (a : Layout) : Prop where
  ordinary : a.ordinary.length≤1+12*z.2.arity
  history : a.history.length≤4+6*NavigationTraversal.count (store P z).dir
  length : a.children.length=z.2.arity
  distinct : (a.children.map Cell.descriptor).Nodup
  rows : Aligned post (masked a (P.page z.1) heap forbidden) fb z a
  seen : ∃f,Screen (Locate.addr post 0) f fb post.tag (Arena.project (mask heap forbidden))
    (P.page z.1) (store post z) ∧ Children post (mask heap forbidden) fb z f

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
