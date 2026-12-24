module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericTwin
import Mathlib.Tactic

/-! Recover the precise sublist heads written by the degree cut and account for the two resulting directory layouts. -/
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

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)
open PageEditMachine (keyRow descRow)
open QueryPageMachine (endpoint)
open BTree.Addressed.DirectoryMachine (Stored)
variable {h₀ h₁ h₂ : Rows 4} {lo hi root_ : ℕ}

namespace Numeric
open NavigationCommit (core ParentTip)
open NavigationRetirement (Owned)
open PagePackMachine (Forest)
open Arena (clearedRows)
open NavigationSpliceRepack (projected)
variable {α : Type} {addr flag : α→ℕ}
  {s₀ s₁ s₂ : NavigationPageArena.Mem}
  {fallback : Item α} {xs : List (Item α)} {arity : ℕ}
  {prev old : List ℕ} {cell hd_ : ℕ} {head : Word}
  {image : Incremental.ResidentBase.Image}

open NavigationRepack (Resident)
open Patch (Encased)
open NavigationPublishSplit (available_kept)
local notation "Packed" => Sentinels.Symbolic.RecordKeys.Store.pack
variable {ys : List (Item ℕ)} {firstKey : Item ℕ}
local notation "beforeCore" => NavigationPublishSplit.available
variable {sL sR : NavigationPublishSplit.Mem} {fallbackL fallbackR : Item ℕ}
    {left right : List (Item ℕ)} {arityR reg' : ℕ}
    {pre tail_ : List Cell} {old_ : List ℕ} {c₀ : Cell}

theorem heads {w' : Word} {d : ℕ}
    (one : ∃row : Fin 6→Word,h.lookup d=some row ∧ row 4=w)
    (two : ∃row : Fin 6→Word,h.lookup d=some row ∧ row 4=w') : w=w' := by
  obtain ⟨v,rd,ptr⟩ := one
  obtain ⟨r,hit,link⟩ := two
  obtain rfl := Option.some.inj (rd.symm.trans hit)
  exact ptr.symm.trans link

set_option maxRecDepth 4096 in
set_option maxHeartbeats 620000 in
theorem partition {time peak} {s t : NavigationPublishSplit.Mem}
    {r : ℕ} {pre tail : List Cell} {c : Cell}
    (resident : NavigationRepack.Resident (externalHeap s.heap (pre++c::tail)) r L.descriptor L.header image n prev old_)
    (spine : Spine s.heap (pre++c::tail)) (head : ∃ row,s.heap.lookup L.descriptor=some row ∧ row 4=NavigationChildren.start (pre++c::tail))
    (dest : s.reg 45=.ptr r) (degree : s.reg 26=.scalar ((pre.length+1:ℕ):ℝ)) (rc : s.reg 48=.scalar (arityR:ℝ))
    (ln : left≠[]) (rn : right≠[])
    (ltip : Ref id (beforeCore (externalHeap s.heap (pre++c::tail)) r L.descriptor L.header prev old_) (.tip fallbackL) i)
    (rtip : Ref id (beforeCore (externalHeap s.heap (pre++c::tail)) r L.descriptor L.header prev old_) (.tip fallbackR) j)
    (leftRefs : List.Forall₂ (fun z e => Ref id (beforeCore (externalHeap s.heap (pre++c::tail)) r L.descriptor L.header prev old_)
      (.tip e) z.descriptor) (pre++[c]) left)
    (rightRefs : List.Forall₂ (fun z e => Ref id (beforeCore (externalHeap s.heap (pre++c::tail)) r L.descriptor L.header prev old_)
      (.tip e) z.descriptor) tail right)
    (bounds : ∀e∈left++right,NavigationBuildMachine.Bounds id slots fb tag (beforeCore (externalHeap s.heap (pre++c::tail)) r L.descriptor L.header prev old_) e)
    (call : NavigationPartition.program.Runs s t time peak)
    (other : t.reg 45=.ptr reg') (second_ : t.reg 2=.ptr R.descriptor)
    (l_ : Output t.heap fb tag slots r L image n fallbackL left (pre.length+1))
    (r_ : Output t.heap fb tag slots reg' R emptyImage 0 fallbackR right arityR) :
    Duplex t.heap fb tag r L (Packed fallbackL left (pre.length+1)).ret ∧
    Duplex t.heap fb tag reg' R (Packed fallbackR right arityR).ret := by
  let cs := pre++c::tail
  let ls := pre++[c]
  let inp := s.base (R:=47) (K:=2)
  obtain ⟨p,pr,pd⟩ := resident.tip.field
  have phys : s.heap.lookup r=some p := localKept _ (cells cs) _ _ (localKept _ prev _ _ pr)
  obtain ⟨m,cut,_,_,lhs,rhs,rHead,destM,dm,gM,frame,rest⟩ := NavigationCut.split_runs inp pre c tail r L.descriptor spine ⟨_,phys,pd⟩ head dest degree
  let x := m.extend (s.extra (R:=47) (K:=2))
  have actual := NavigationCut.program.bank_runs (s.extra (R:=47) (K:=2)) cut
  rw [Store.extend_base] at actual
  change externalHeap x.heap cs=externalHeap s.heap cs at rest
  have leftHd : NavigationChildren.start cs=NavigationChildren.start ls := by cases pre <;> rfl
  have separated_ := NavigationPartition.separated resident
  have memCut : c.address∈cells cs := List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self)
  have nc := (separated_ c.address memCut).1
  have nd : L.descriptor≠c.address := fun eq => nc (by simp [eq])
  obtain ⟨row,dr,list⟩ := head
  have dx : x.heap.lookup L.descriptor=some row := (frame L.descriptor nd).trans dr
  let z := ((x.put 47 (NavigationChildren.start tail)).put 17 (NavigationChildren.start ls)).put 40 (.scalar ((pre.length+1:ℕ):ℝ))
  have prep : NavigationPartition.select.exec x=some z := by
    simp [NavigationPartition.select,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,z,show x.reg 17=NavigationChildren.start tail from rHead,
      show x.reg 46=.ptr L.descriptor from dm,dx,list.trans leftHd,show x.reg 26=.scalar ((pre.length+1:ℕ):ℝ) from gM.trans degree]
  have local_ : NavigationRepack.Resident (externalHeap z.heap cs) r L.descriptor L.header image n prev old_ := rest ▸ resident
  have full_ := NavigationSpliceRepack.lift local_ (localKept z.heap (cells cs))
  have keep : Kept (beforeCore (externalHeap s.heap cs) r L.descriptor L.header prev old_) (beforeCore z.heap r L.descriptor L.header prev old_) := by
    rw [←rest];exact NavigationSpliceRepack.core_kept (NavigationSpliceRepack.hide (localKept z.heap (cells cs)) prev) r L.descriptor L.header old_
  have splitCells : cells cs=cells ls++cells tail := by simp [cs,ls,cells,List.append_assoc]
  have leftFree (i) (mem : i∈cells ls) := separated_ i (splitCells ▸ List.mem_append_left _ mem)
  have rightFree (i) (mem : i∈cells tail) := separated_ i (splitCells ▸ List.mem_append_right _ mem)
  have lf := NavigationPartition.packable id ls r L.descriptor L.header prev old_ left lhs.chain leftFree (leftRefs.imp (fun _ _ h => h.mono keep))
  have rf := NavigationPartition.packable id tail r L.descriptor L.header prev old_ right rhs.chain rightFree (rightRefs.imp (fun _ _ h => h.mono keep))
  obtain ⟨t',_,e,_,_,_,_,_,pub,_,two,_,_,_,lstate,rstate,_⟩ :=
    NavigationPublishSplit.publish_runs id slots z r L.descriptor L.header fallbackL fallbackR left right (pre.length+1) arityR prev old_
      full_ ⟨_,dx,list.trans leftHd⟩ destM rfl rfl rfl rc ln rn (ltip.mono keep) (rtip.mono keep) lf rf
      (fun e mem => (bounds e (List.mem_append_left _ mem)).mono keep) (fun e mem => (bounds e (List.mem_append_right _ mem)).mono keep)
  have all_ := Routine.seq_runs 0 actual (Routine.seq_runs 0 (NavigationPartition.select.sound 0 prep).1 pub)
  have eq := PairPage.identical call all_
  subst t'
  have next : e=R.descriptor := Word.ptr.inj (two.symm.trans second_)
  subst e
  have frontL : NavigationChildren.start ls=NavigationChildren.start L.children := heads lstate.head l_.published.head
  have frontR : NavigationChildren.start tail=NavigationChildren.start R.children := heads rstate.head r_.published.head
  rw [frontL] at lf
  rw [frontR] at rf
  exact twin (s:=z) full_ destM frontL frontR rfl rc ln rn (ltip.mono keep) (rtip.mono keep) lf rf
    (fun e mem => (bounds e (List.mem_append_left _ mem)).mono keep)
    (fun e mem => (bounds e (List.mem_append_right _ mem)).mono keep) pub other l_ r_

end Numeric

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
