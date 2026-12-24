module

public import DCH.Hull.ChartBucketRisePatchTrioMasks
import Mathlib.Tactic

/-! The two newly published pages are both editable in their own projected heaps. -/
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

variable {ids : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ}
    {left right : Parent} {mk ml mr : ℕ}

variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)

include all_
set_option maxHeartbeats 500000 in
theorem trio_children
    (seed_ : Seeded post epoch fb z l k' p names dst (frame.keys∪images post b))
    (ptr : u.reg 45=.ptr (c.page z.1)) (count : u.reg 26=.scalar ((degree c.exponent:ℕ):ℝ))
    (rightCount : u.reg 48=.scalar ((z.2.arity+1-degree c.exponent:ℕ):ℝ))
    (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity) (pos : 0<degree c.exponent)
    {time peak} (exec : Rise.divide.Runs u v time peak)
    (clear : ∀i,marker u.heap a.descriptor=some (.ptr i) → i∉source.keys) :
    let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    let i := epoch.tree.fresh
    let layout_ := front i (z.1,l) (platform names z) L R
    let ids := ({i,z.1,i+2} : Finset ℕ)
    let h := mask dst.heap frame.keys
    ∃marks,Zoning P b' h source ids layout_ marks ∧
      BuiltIn P b' h source fb ids layout_ marks 0 (z.1,l) ∧
      BuiltIn P b' h source fb ids layout_ marks 0 (i+2,k') := by
  let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
  let R := second a r epoch j (degree c.exponent) d hd ord' nav'
  let i := epoch.tree.fresh
  let T := platform names z
  let X : Parent := (z.1,l)
  let Y : Parent := (i+2,k')
  let ids : Finset ℕ := {i,z.1,i+2}
  let layout_ := front i X T L R
  have st := all_.st
  have ln := all_.ln
  have made := all_.made
  have guard_ : Guard c post epoch fb x z o a r u (frame.keys∪images post b) :=
    ⟨all_.inside,all_.guarded.wired,fun i hit bad => (Finset.mem_union.mp bad).elim
      (all_.intact.tip i hit) (st.tip i hit)⟩
  obtain ⟨low,high⟩ := divide_screen st.prep st.contents guard_ ptr count rightCount pos full cached exec made
  obtain ⟨mk,ml,mr,design⟩ := trio_zones all_ seed_ cached full pos clear
  obtain ⟨mk',house⟩ := shelter all_ seed_
  have top : marker (mask dst.heap frame.keys) T.descriptor=some (.ptr mk) := by
    simpa only [front,trio,ite_true] using design.mark _ (Finset.mem_insert_self ..)
  have sameMark := Word.ptr.inj (Option.some.inj (house.here.symm.trans top))
  subst mk'
  obtain ⟨_,lk,rk⟩ := parts st made
  have data := crown all_ cached full pos
  have lhs := data.children.first
  have rhs := data.children.second
  obtain ⟨_,_,_,up⟩ := all_.upper cached full pos
  obtain ⟨_,_,lhs_⟩ := up.left
  obtain ⟨_,_,rhs_⟩ := up.right
  have addr := (ln.old _ ((st.g.active _).mpr (Or.inr st.active))).2.1.trans (st.g.address _ st.active)
  have older : z.1 < i := ln.earlier
  have lo : i≠X.1 := older.ne'
  have hi : i≠Y.1 := by dsimp [Y];omega
  have ne : X.1≠Y.1 := by dsimp [X,Y];omega
  have mx : X.1∈ids := by simp [ids,X]
  have my : Y.1∈ids := by simp [ids,Y]
  have layoutL : layout_ X.1=L := by simp [layout_,front,lo.symm]
  have layoutR : layout_ Y.1=R := by simp [layout_,front,hi.symm,ne.symm]
  have lm : marker (mask dst.heap frame.keys) L.descriptor=some (.ptr ml) := by
    have eq : trio i X mk ml mr X.1=ml := by simp [trio,lo.symm]
    rw [←layoutL,←eq];exact design.mark _ mx
  have rm : marker (mask dst.heap frame.keys) R.descriptor=some (.ptr mr) := by
    have eq : trio i X mk ml mr Y.1=mr := by simp [trio,hi.symm,ne.symm]
    rw [←layoutR,←eq];exact design.mark _ my
  have leftPtr : P.page X.1=c.page z.1 := addr
  have rightPtr : P.page Y.1=p := ln.sibling.1
  have lk : Preserves (a.kept (c.page z.1) u.heap) (L.kept (P.page X.1) v.heap) := by rw [leftPtr];exact lk
  rw [←leftPtr] at low high
  rw [←rightPtr] at rk low high
  have same (t : Parent) : store post t=namedSide c t.2 := by
    change namedSide post t.2=_
    simp only [namedSide,st.g.tag]
  have flip := design.distinct mx my ne
  change ∃marks,Zoning P b' (mask dst.heap frame.keys) source ids layout_ marks ∧
      BuiltIn P b' (mask dst.heap frame.keys) source fb ids layout_ marks 0 X ∧
      BuiltIn P b' (mask dst.heap frame.keys) source fb ids layout_ marks 0 Y
  refine ⟨_,design,?_,?_⟩
  · rw [BuiltIn,layoutL]
    refine one_protected all_ (t_:=X) (L:=L) (R:=R) (image:=emptyImage) (n:=0) design mx layoutL (triple_left (c:=P) (i:=i) (left:=X) (right:=Y) (T:=T) (L:=L) (R:=R) (mk:=mk) (ml:=ml) (mr:=mr) lo hi ne) house.fresh lk rk
      rhs.reserved.physical rm ?_ flip lhs (lower_back lhs_) ?_ (flags_match a r epoch post) ?_
    · rw [rightPtr];exact made.twins.right.resident
    · dsimp only [X];rw [(items st.g.tag cached full pos st.prep.length made.outcome z.1).1]
      exact List.forall₂_take (degree c.exponent) (all_.guarded.ready j).1
    · rw [same];exact low
  · rw [BuiltIn,layoutR]
    refine one_protected all_ (t_:=Y) (L:=R) (R:=L) (image:=(b (c.page z.1)).image) (n:=(b (c.page z.1)).history) design my layoutR (triple_right (c:=P) (i:=i) (left:=X) (right:=Y) (T:=T) (L:=L) (R:=R) (mk:=mk) (ml:=ml) (mr:=mr) lo hi ne) house.fresh rk lk
      lhs.reserved.physical lm ?_ flip.symm rhs (lower_back rhs_) ?_ (flags_match a r epoch post) ?_
    · rw [leftPtr];exact made.twins.left.resident
    · dsimp only [Y,i];rw [(items st.g.tag cached full pos st.prep.length made.outcome (epoch.tree.fresh+2)).2]
      exact List.forall₂_drop (degree c.exponent) (all_.guarded.ready j).1
    · rw [same];exact high

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
