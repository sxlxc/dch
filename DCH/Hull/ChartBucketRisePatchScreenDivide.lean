module

public import DCH.Hull.ChartBucketRisePatchScreenOverflow
import Mathlib.Tactic

/-! Recover the two independently readable pages from the actual divide trace. -/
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

open NavigationRepack (Resident)
open NavigationPublishSplit (Published available)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open Shield (More marker Visible)
open NavigationSpliceRepack (hide localKept)
open NavigationChildren (start)
open Incremental.ResidentBase (Image emptyImage)
open Merger.Physical.BridgeCode
variable {α : Type} {addr token : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image : Image} {reg : ℕ} {item₁ item₂ : Item α}
    {A' B : Finset ℕ} {base : Rows 4}


theorem divide_screen (prep : Prepared c post epoch fb x z o a r u)
    (contents : Contains u.heap a (c.page z.1) slot)
    (guard_ : Guard c post epoch fb x z o a r u A)
    (ptr : u.reg 45=.ptr (c.page z.1)) (count : u.reg 26=.scalar ((degree c.exponent:ℕ):ℝ))
    (rightCount : u.reg 48=.scalar ((z.2.arity+1-degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) (full : 2*degree c.exponent≤z.2.arity)
    (cached : Cached epoch.tree.extents 1 z)
    {time peak} (exec : Rise.divide.Runs u v time peak)
    (made : Divided c post epoch fb x z o a r u v slot A l k' j p d hd ord nav ord' nav') :
    ScreenPair (Locate.addr post 0) (flags a r epoch) v.heap fb post.tag (A∪(cells ((joined r j).drop (degree c.exponent))).toFinset)
      (A∪(cells ((joined r j).take (degree c.exponent))).toFinset) (c.page z.1) a.descriptor p d
      (namedSide c l) (namedSide c k') := by
  let s := u.base (R:=49) (K:=14)
  obtain ⟨refs_,bounds⟩ := wire_parts guard_.wired
  have safe := guard_.safe
  rw [projected_mask] at refs_ bounds
  have spine := prep.spine
  have held := prep.head
  unfold Contains at contents
  unfold Layout.kept at safe
  rw [prep.children] at contents refs_ bounds spine held safe
  have low : lo c epoch x z o∈entries c epoch x z o := List.mem_append_right _ List.mem_cons_self
  have high : hi c epoch x z o∈entries c epoch x z o :=
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨_,_,_,_,low_⟩ := (bounds _ low).indexed _ List.mem_cons_self
  obtain ⟨_,_,_,_,high_⟩ := (bounds _ high).indexed _ List.mem_cons_self
  obtain ⟨t,j',p',d',_,_,sl,sr,out,run,two_,snd,lhs,rhs,proof_⟩ :=
    overflow_screen (Locate.addr post 0) (flags a r epoch) s (c.page z.1) a.descriptor a.header
      (store c z) (focusAt c z x) (degree c.exponent) (lo c epoch x z o) (hi c epoch x z o) r.one r.two
      r.pre r.current r.rest a.ordinary a.history contents spine prep.prior held ptr prep.cursor prep.first
      prep.second count rightCount positive full prep.length low_ high_ refs_ bounds safe guard_.tip
  change changed c epoch x z o=.two sl sr at out
  rw [named cached,made.outcome] at out
  obtain ⟨rfl,rfl⟩ := BTree.Growth.two.inj out
  have call := NavigationOverflow.program.bank_runs (u.extra (R:=49) (K:=14)) run
  unfold s at call;rw [Store.extend_base] at call
  obtain rfl := PairPage.identical exec call
  have bank (i : Fin 49) : (t.extend (u.extra (R:=49) (K:=14))).reg (Fin.castAdd 14 i)=t.reg i := by
    simp only [Store.extend,Fin.addCases_left]
  have desc : d'=d := Word.ptr.inj (((bank 2).trans two_).symm.trans made.second)
  have ptr' : p'=p := Word.ptr.inj (((bank 45).trans snd).symm.trans made.right)
  subst d';subst p'
  obtain rfl := joined_same (r:=r) (i:=j) (j:=j') (g:=degree c.exponent)
    (h:=t.heap) (d:=a.descriptor) (p:=d)
    ⟨made.split_.left.head,made.split_.leftChildren⟩ ⟨made.split_.right.head,made.split_.rightChildren⟩ lhs rhs
  exact proof_

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
