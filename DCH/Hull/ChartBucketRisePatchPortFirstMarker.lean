module

public import DCH.Hull.ChartBucketRisePatchPortCommand
public import DCH.Hull.ChartBucketRisePatchEndpointInitial
import Mathlib.Tactic

/-! A masked resident's third field identifies the same terminal in the complete heap. -/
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

open Perturb Filter
namespace InPlacePort
open Renew (Cursor high)
open Feed (Pins)
local notation "κ" => Renew.low
local notation "ξ" => NavigationRoute.port

variable {N M : ℕ} {s₀ t₀ : Renew.Mem} {row : Batch.Cell}
    {s₁ t₁ : Renew.Mem} {cur : Word}

open Sentinels.Symbolic (endpoints)
variable {rs : List Sentinels.Symbolic.Report} {rep : Sentinels.Symbolic.Report} {ticket : Point→ℕ}
    {gone : List ℕ} {xs : List Leaf}

theorem mark_read (phys : Contains (mask h A) a p slot) :
    Held (Arena.project h) p 3 (.ptr a.descriptor) ∧
    ∃i,marker (mask h A) a.descriptor=some (.ptr i) ∧
      marker h a.descriptor=some (.ptr i) ∧
      i∉A ∧ ∃row,h.lookup i=some row ∧ row 0=.nil ∧ row 1=.nil := by
  obtain ⟨page_,seen,ptr⟩ := phys.tip.field
  obtain ⟨row,k,rd,edge,_,entry⟩ := phys.tip.descriptor
  have read := (exposed (a:=a) (h:=mask h A) rd).2.2
  rw [←NavigationSpliceRepack.projectedCore] at entry
  obtain ⟨v,found,eq⟩ := LeafPage.Numeric.physical entry
  have hard := a.subset _ _ _ _ found
  have off : k∉A := by
    have mem := Finmap.mem_of_lookup_eq_some hard
    change k∈(mask h A).keys at mem
    rw [mask_keys] at mem
    exact (Finset.mem_sdiff.mp mem).2
  exact ⟨⟨_,LeafPage.data (mask_keep _ _ _ _ (exposed (a:=a) (h:=mask h A) seen).2.2),ptr⟩,
    k,by rw [Shield.marker,read,Option.map_some,edge],
    by rw [Shield.marker,mask_keep _ _ _ _ read,Option.map_some,edge],
    off,v,mask_keep _ _ _ _ hard,congrFun eq 0,congrFun eq 1⟩

theorem opaque_side {tag : Point→ℕ} {arg_ : Sentinels.Symbolic.RecordKeys.Cut} (input : SideAt fb tag source j arg_)
    (same : Preserves source h)
    (zero : ∃row,h.lookup i=some row ∧ row 0=.nil ∧ row 1=.nil) :
    SideAt fb tag (mask source {i}) j arg_ := by
  obtain ⟨row,rd,l,r⟩ := zero
  have free : PairPage.Opaque (Arena.project source) {i} := by
    intro p hit v vd x
    obtain rfl := Finset.mem_singleton.mp hit
    obtain ⟨u,ur,rfl⟩ := LeafPage.Numeric.physical vd
    obtain rfl := Option.some.inj (rd.symm.trans (same _ _ ur))
    exact ⟨fun eq => Word.noConfusion (l.symm.trans eq),fun eq => Word.noConfusion (r.symm.trans eq)⟩
  exact ⟨by rw [mask_project];exact free.cut input.1,input.2⟩

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
