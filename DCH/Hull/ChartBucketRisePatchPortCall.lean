module

public import DCH.Hull.ChartBucketRisePatchPortBanks
import Mathlib.Tactic

/-! A physical command endpoint, from a row pointer through search, edit and ascent back to the next ready cursor. -/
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

def fee (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) := 8+1+(directTime N M c epoch x+1+4)
def space (size : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  size+12+keyTime c epoch x+Rise.cap c epoch x

theorem call_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Endpoint c m s₁.heap frame epoch fb q w)
    (cursor : Cursor c w (.ptr j) s₁)
    (logical : Packet.Current c epoch) (x : Leaf) (fit_ : Fits c epoch x)
    (field : Fin 6) (rd : q.lookup j=some row) (ptr : row field=.ptr i)
    (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (degree_ : s₁.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) (onSplit : Local) :
    ∃t : Renew.Mem,∃post b,(call onSplit field).Runs s₁ t
        (fee N M c epoch x) (space s₁.size c epoch x) ∧
      Cursor post (t.reg (high 2)) (.ptr j) t ∧
      Pins s₁ t ∧
      t.reg degreeSlot=s₁.reg degreeSlot ∧
      Executed c post b epoch x fb q frame s₁.heap t.heap (t.reg (high 2)) ∧
      post.potential b (Split.inserted c epoch x)≤c.potential m epoch := by
  obtain ⟨u,first,eq,arg,ptr_,side,d,regs,aux_⟩ := setup_runs old cursor field rd ptr
  have heap : (base u).heap=s₁.heap := eq
  have init_ : Endpoint c m (base u).heap frame epoch fb q w := by rw [heap];exact old
  obtain ⟨dst_,post,b,next_,go,done,same,cost⟩ := init_.runs limit compareTime logical x fit_ input
    arg ptr_ side (d.trans degree_) positive ((wide u).extra (K:=16)) onSplit
  obtain ⟨v,body,link,protect,d₁⟩ := work_runs u go
  have root_ : v.reg (high 1)=post.root := (protect _).trans ((regs _).trans (cursor.root.trans same.symm))
  rw [←link,heap] at done
  obtain ⟨t,last,final_,nav,keep,d₂⟩ := save_runs done.endpoint root_
  have both := Routine.seq_runs (high 6) first (Routine.seq_runs (high 6) body last)
  have bound : peak (base u) c epoch x=space s₁.size c epoch x := by
    unfold peak space;rw [show (base u).size=s₁.size from congrArg (fun a => a.keys.card) heap]
  have preserved (j) (hj : j≠2) : t.reg (high j)=s₁.reg (high j) :=
    (keep j hj).trans ((protect _).trans (regs _))
  refine ⟨t,post,b,both.mono le_rfl ?_,⟨(keep _ (by decide)).trans root_,rfl,
    (preserved 4 (by decide)).trans cursor.current,(preserved 5 (by decide)).trans cursor.zero,
    (preserved 6 (by decide)).trans cursor.flag⟩,
    ⟨preserved 0 (by decide),preserved 3 (by decide)⟩,d₂.trans (d₁.trans aux_),?_,cost⟩
  · exact max_le (by unfold space;omega) (max_le bound.le (body.output_size.trans bound.le))
  · rw [final_,nav];exact done

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
