module

public import DCH.Hull.ChartBucketRisePatchCascadePublishProspect
import Mathlib.Tactic

/-! Allocate the two children on the actual split execution. Later phases only supply the recorded page identity and preserve its visible data. -/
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

set_option maxRecDepth 4096 in
theorem birth {B : Finset ℕ} {time space}
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (eq : before.heap=own ∪ frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (stable : Stream.Stable c own m epoch fb w)
    (logical : Packet.Current c epoch)
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (covered : Assigned ids height nodeX)
    (positive : 0<degree c.exponent)
    (full : 2*degree c.exponent≤(bottom c x height nodeX).2.arity)
    (call : Rise.divide.Runs u v time space)
    (sub : B⊆guardedArea c m own mid (outsideZones c layout_ marks ids (bottom c x height nodeX).1))
    (add : Admissions epoch page post b h requested P b' k)
    (joint : Joint P.registry P.extra P.pages P.page P.point after db.links b')
    (mem : epoch.tree.fresh+2∈requested)
    (ptr : v.reg 45=.ptr (page (epoch.tree.fresh+2)))
    (later : Kept (Arena.project (mask v.heap B)) (Arena.project h)) :
    let z := bottom c x height nodeX
    let n := epoch.tree.fresh+2
    let ext := mask mid.heap own.keys
    ∃l k' layout' marks',fixed c epoch x z (order c x (height+1) nodeX)=.two l k' ∧
      Hold post P b b' v.heap ext source ∧
      Forked post P b b' u.heap v.heap ext source fb ids layout_ marks z.1 n B 0 (z.1,l) (n,k') layout' marks' := by
  obtain ⟨r',l,k',j,p,d,hd,ol,nl,or_,nr,cut_⟩ :=
    cleaved start_ eq old keys input stable logical tree_ positive full call
  let z := bottom c x height nodeX
  let E := outsideZones c layout_ marks ids z.1
  have g_ := start_.stage.g
  have active := start_.stage.active
  have fresh_ : epoch.tree.fresh+2∉ids := by
    intro hit
    have small := tree_.ready.limit _ (tree_.zones.active _ hit)
    omega
  have member : z.1∈ids := ((tree_.owned old stable logical).bottom_input x).1
  have old_ := initial start_ eq tree_ covered add
  have supp := opening start_ add joint
  have addr (i) (hi : i∈ids) : P.page i=c.page i :=
    (add.previous _ ((g_.active _).mpr (Or.inr (tree_.zones.active _ hi)))).trans
      (g_.address _ (tree_.zones.active _ hi))
  have oldslot := (named_slot add (start_.stage.old.index.joint.allocated _
    ((g_.active _).mpr (Or.inr active)))).2
  rw [g_.address _ active] at oldslot
  have here : page (epoch.tree.fresh+2)=p := Word.ptr.inj (ptr.symm.trans cut_.made.right)
  have away : p∉B := fun hit =>
    off (Payload.kept cut_.parts.2.2 (cut_.guard_.safe (sub hit))) List.mem_cons_self
  obtain ⟨admitted,right,slot'⟩ := incoming_slot add mem here cut_.storage.2 away later
  have same : outsideZones P layout_ marks ids z.1=E := by
    unfold E outsideZones zoneSet
    exact Finset.biUnion_congr rfl (fun i hi => by
      rw [zone,zone,addr i (Finset.mem_erase.mp hi).2])
  have ext : outsideZones P layout_ marks ids z.1⊆guardedArea c m own mid E := by
    rw [same];exact Finset.subset_union_left.trans Finset.subset_union_right
  have images_ : images P b'⊆guardedArea c m own mid E := by
    rw [add.images_]
    exact start_.image_le.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  obtain ⟨plan,marks',made⟩ := cut_.forked old_ supp start_.stage.old.index.joint.live rfl member fresh_
    admitted (addr _ member) oldslot right slot' g_.tag add.same_tag start_.checked.cached full positive
    ext sub images_
  exact ⟨l,k',plan,marks',cut_.made.outcome,
    supp.through old_ made.rewrite_.subset made.rewrite_.kept,made⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
