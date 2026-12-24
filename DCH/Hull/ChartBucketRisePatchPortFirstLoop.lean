module

public import DCH.Hull.ChartBucketRisePatchPortFirstStep
import Mathlib.Tactic

/-! The empty-chart insertion and continuation through a fitting suffix share the same charge as an established chart. -/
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

def firstLoop (onSplit : Local) : Renew.Prog := .seq (high 6) firstStep (loop onSplit)

theorem first_account (N M : ℕ) (c : Config) (epoch : Epoch) (rep : Sentinels.Symbolic.Report)
    (rs : List Sentinels.Symbolic.Report) :
    41451+bill N M c (Feed.next c epoch rep) rs≤bill N M c epoch (rep::rs) ∧
    86+growth c (Feed.next c epoch rep) rs≤growth c epoch (rep::rs) := by
  have eq : (Renew.keys c epoch (rep::rs)).time =
      keyTime c epoch rep.lo+(keyTime c (Split.inserted c epoch rep.lo) rep.hi+
        (Renew.keys c (Feed.next c epoch rep) rs).time+1)+1 := rfl
  have enough : 41451≤rate N M := by unfold rate;omega
  unfold bill growth
  rw [eq]
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem firstLoop_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (union : s₁.heap=own ∪ frame)
    (dis : own.Disjoint frame) (old : Archive c own m epoch q fb)
    (empty : epoch.tree.root=.empty) (initial : epoch.tree.fresh=0) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch gone ticket (rep::rs))
    (born : Stream.Input c q fb ticket (s₁.reg (high 0)) (rep::rs))
    (room : Allows c (Feed.next c epoch rep) (endpoints rs))
    (degree_ : s₁.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ)) (onSplit : Local) :
    ∃t post b,(firstLoop onSplit).Runs s₁ t (bill N M c epoch (rep::rs))
        (s₁.size+growth c epoch (rep::rs)) ∧
      Progress c post m b epoch (Stream.inserted c epoch (rep::rs)) fb q frame s₁ t .nil := by
  have positive : 0<degree c.exponent := Nat.lt_of_lt_of_le (by decide) (epoch_parameters large).1
  obtain ⟨j,row,arg,rd,_,_,rest⟩ := show Stream.Input c q fb ticket (s₁.reg (high 0)) (rep::rs) from born
  obtain ⟨u,mid,g,step,done⟩ := firstStep_runs union dis old empty initial blank logical born arg rd
  have next : Current c (Feed.next c epoch rep) := ((Current.initial large logical).more _).more _
  have d : u.reg degreeSlot=.scalar ((degree mid.exponent:ℕ):ℝ) := by
    rw [done.degree_,degree_,done.resume.exponent]
  have pos : 0<degree mid.exponent := by rw [done.resume.exponent];exact positive
  obtain ⟨v,post,b,run,after⟩ := loop_runs limit compareTime done.state done.cursor
    (next.transfer done.resume) (done.resume.born _ _ _ rest) (room.transfer done.resume) d pos onSplit
  have full := Routine.seq_runs (high 6) step run
  have size := step.output_size
  obtain ⟨same,time⟩ := Feed.same_keys done.resume (Feed.next c epoch rep) rs
  rw [same] at after
  obtain ⟨paid,bound⟩ := first_account N M c epoch rep rs
  refine ⟨v,post,b,full.mono ?_ ?_,done.trans after⟩
  · unfold bill at *
    rw [time]
    omega
  · unfold growth at *
    rw [time]
    omega

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
