module

public import DCH.Hull.ChartBucketRisePatchMeet
import Mathlib.Tactic

/-! Intersect observations of lower children with the rows protected from secondary writes. -/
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

open Patch (Pin Foot Ports Shell Meet)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept Ref)
open Carry (key)
variable {α : Type} {addr labels labels' : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α} {entry_ : Item α}
    {t_ : Rows 6} {f_ : Shell} {pin : Ports} {cell : Cell} {A' B remaining above : Finset ℕ}
    {base : Rows 4} {layout_ : ℕ→Layout} {ids : Finset ℕ}


theorem meet (g : Rows 6) (A B : Finset ℕ) :
    Meet (Arena.project (mask g A)) (Arena.project (mask g B)) (Arena.project (mask (mask g A) B)) := by
  constructor
  intro i v w rd hit
  rw [mask_project,mask_lookup] at rd hit
  split at rd
  · contradiction
  rename_i free
  split at hit
  · contradiction
  rename_i off_
  exact ⟨Option.some.inj (rd.symm.trans hit),by rw [mask_project,mask_project,
    lookup_mask _ off_,lookup_mask _ free,rd]⟩

theorem align_meet
    (one : List.Forall₂ (Located c (mask h A) fb keys) cs es)
    (two : List.Forall₂ (Located c (mask h B) fb keys) cs es) :
    List.Forall₂ (Located c (mask (mask h A) B) fb keys) cs es := by
  have same := meet h A B
  induction one with
  | nil => exact .nil
  | @cons u item_ _ _ before _ ih =>
    cases two with
    | cons after_ old =>
      obtain ⟨y,eq1,seat,ptr⟩ := before
      obtain ⟨t,eq2,seat',ptr'⟩ := after_
      have sites := congrArg Item.data (eq1.symm.trans eq2)
      have addr : y.1=t.1 := congrArg (fun v : Named => v.1) sites
      have payload : Key.named c.tag y.2=Key.named c.tag t.2 := congrArg Prod.snd sites
      have closed_ := seat'.use.closed
      rw [←addr] at ptr' closed_
      obtain ⟨v,rd,first_,second_⟩ := seat.page
      obtain ⟨_,hit,_⟩ := seat'.page
      rw [←addr,mask_lookup] at hit
      split at hit
      · contradiction
      rename_i away
      refine .cons ⟨y,eq1,⟨seat.live,⟨v,(lookup_mask _ away).trans rd,first_,second_⟩,?_,
        (same.field seat.use.closed closed_).2⟩,(same.field ptr ptr').2⟩ (ih old)
      intro α addr_ slots arg page_ offset
      have current := seat'.use.bound addr_ slots arg (addr ▸ page_) (addr ▸ offset)
      rw [←payload] at current
      exact same.bound (seat.use.bound addr_ slots arg page_ offset) current

theorem meet_bound
    (one : Bounds addr labels fb tag (Arena.project (mask h A)) entry_)
    (two : Bounds addr labels' fb tag (Arena.project (masked a p h B)) entry_) :
    Bounds addr labels fb tag (Arena.project (mask (mask h A) B)) entry_ :=
  (meet h A B).bound one (two.mono (NavigationSpliceRepack.projected (hide_ _)))
where
  hide_ (B : Finset ℕ) : Preserves (masked a p h B) (mask h B) :=
    NavigationSpliceRepack.hide (a.subset p h) B.toList

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
