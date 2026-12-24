module

public import DCH.Hull.ChartBucketRisePatchSeed
import Mathlib.Tactic

/-! Root creation with a permanent marker outside the old heap and the layout used on the subsequent edit. -/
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


def rootPair (id_ : Branch→ℕ) (node other : Branch) :=
  PairPage.pair (Patch.addressed id_ (entry node)) (Patch.addressed id_ (entry other))

theorem parent_seed (old : Detached c src.heap m epoch) (unused : ¬c.active i)
    (left : NavigationBuildMachine.Bounds id_ pick fb c.tag (Arena.project (mask src.heap A)) (entry node))
    (right : NavigationBuildMachine.Bounds id_ pick fb c.tag (Arena.project (mask src.heap A)) (entry other))
    (live : A⊆src.heap.keys)
    (lo : src.reg 0=.ptr (id_ node)) (hi : src.reg 1=.ptr (id_ other)) :
    ∃dst post b mid p d hd cs ord nav,Rise.parent.Runs src dst 41114 (src.size+64) ∧
      Fork c post m b src.heap mid dst.heap epoch i p d hd id_ pick node other fb c.tag cs ord nav A ∧
      dst.reg 0=.ptr p ∧ dst.reg 47=src.reg 47 ∧ dst.reg 48=src.reg 48 ∧
      (∀keys,Seed fb c.tag src.heap dst.heap A p (rootLayout d hd ord nav cs keys) (rootPair id_ node other)) := by
  let low := src.base (R:=47) (K:=16)
  have widen := NavigationSpliceRepack.projected (mask_keep src.heap A)
  obtain ⟨t,p,d,hd,cs,ord,nav,go,ptr,made⟩ := PairPage.program_runs low (left.mono widen) (right.mono widen) lo hi
  have shield := Shield.pair go ptr made left right lo hi live
  have call := PairPage.program.bank_runs (src.extra (R:=47) (K:=16)) go
  unfold low at call
  rw [Store.extend_base] at call
  let tmp := t.extend (src.extra (R:=47) (K:=16))
  have up : tmp.reg 45=.ptr p := (Flat.low t (src.extra (R:=47) (K:=16)) 45).trans ptr
  have slot := made.vacant (show At (pause c) src.heap m (detach epoch) from old)
  have fresh : Vacant c m t.heap p hd := ⟨slot.page,slot.free,slot.blank⟩
  obtain ⟨dst,post,b,step,receipt,back,keep,keep'⟩ :=
    admitPage_runs (src:=tmp) (old.grow made.keep) fresh unused up
  have all_ := Routine.seq_runs 62 call step
  have cost : tmp.size≤src.size+60 := go.output_size
  have fork : Fork c post m b src.heap t.heap dst.heap epoch i p d hd id_ pick node other fb c.tag cs ord nav A :=
    ⟨made,shield.1,shield.2,cost,old,receipt⟩
  refine ⟨dst,post,b,t.heap,p,d,hd,cs,ord,nav,all_.mono (by decide) ?_,
    fork,back,keep,keep',?_⟩
  · change max (src.size+60) (tmp.size+4)≤src.size+64
    omega
  intro keys
  have seed_ := seed_pair (a:=rootLayout d hd ord nav cs keys) low left right lo hi live go ptr made
  refine ⟨seed_.state.mono (receipt.projected A),fun i hit => seed_.terminal i ?_⟩
  exact (root_storage fork keys).2.symm.trans hit


end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
