module

public import DCH.Hull.ChartBucketRisePatchPortBody
import Mathlib.Tactic

/-! A single fixed repeat-while program processes an arbitrary stream of fitting endpoints. Its ledger includes all stack allocations and frees. -/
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

theorem loop_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Endpoint c m s₁.heap frame epoch fb q w)
    (cursor : Cursor c w cur s₁) (current_ : Current c epoch)
    (input : Stream.Input c q fb ticket cur rs)
    (room : Allows c epoch (endpoints rs))
    (degree_ : s₁.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) (onSplit : Local) :
    ∃t post b,(loop onSplit).Runs s₁ t (bill N M c epoch rs) (s₁.size+growth c epoch rs) ∧
      Progress c post m b epoch (Stream.inserted c epoch rs) fb q frame s₁ t .nil := by
  induction rs generalizing c epoch m w cur s₁ with
  | nil =>
    have eq : cur=.nil := input
    subst cur
    have no : test.target s₁=some false := by
      change Renew.test.target s₁=some false
      simp [Renew.test,Comparison.target,cursor.zero,cursor.flag,ResidentCommands.marker]
    have least : 1≤bill N M c epoch [] := by change 1≤rate N M*1;unfold rate;omega
    refine ⟨s₁,c,m,(Routine.while_done no).mono least (Nat.le_add_right ..),?_,
      Buckets.Continuation.id ..,?_,⟨rfl,rfl⟩,rfl,le_rfl,fun _ _ => rfl,fun _ live => ⟨live,rfl,rfl⟩⟩
    · have nav : s₁.reg (high 2)=w := cursor.nav
      rw [nav];exact old
    · have nav : s₁.reg (high 2)=w := cursor.nav
      rw [nav];exact cursor
  | cons rep rs ih =>
    obtain ⟨j,row,rfl,rd,both,_,rest⟩ := input
    have yes : test.target s₁=some true := by
      change Renew.test.target s₁=some true
      simp [Renew.test,Comparison.target,cursor.zero,cursor.flag,ResidentCommands.marker]
    obtain ⟨lo,hi,tail⟩ := room.cons
    obtain ⟨u,mid,g,step,done⟩ := body_runs limit compareTime old cursor current_ lo hi rd both
      degree_ positive onSplit
    have next : Current c (Feed.next c epoch rep) := (current_.more _).more _
    have d : u.reg degreeSlot=.scalar ((degree mid.exponent:ℕ):ℝ) := by
      rw [done.degree_,degree_,done.resume.exponent]
    have pos : 0<degree mid.exponent := by rw [done.resume.exponent];exact positive
    obtain ⟨v,post,b,run,after⟩ := ih done.state done.cursor (next.transfer done.resume)
      (done.resume.born _ _ _ rest) (tail.transfer done.resume) d pos
    have full := Routine.while_step yes step run
    have size := step.output_size
    obtain ⟨same,time⟩ := Feed.same_keys done.resume (Feed.next c epoch rep) rs
    rw [same] at after
    obtain ⟨paid,bound⟩ := account N M c epoch rep rs
    refine ⟨v,post,b,full.mono ?_ ?_,done.trans after⟩
    · unfold bill;rw [time];exact paid
    · unfold growth at *
      rw [time];omega

theorem program_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Endpoint c m s₁.heap frame epoch fb q (s₁.reg (high 2)))
    (root_ : s₁.reg (high 1)=c.root) (current_ : Current c epoch)
    (input : Stream.Input c q fb ticket (s₁.reg (high 0)) rs)
    (room : Allows c epoch (endpoints rs))
    (degree_ : s₁.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) (onSplit : Local) :
    ∃t post b,(program onSplit).Runs s₁ t (bill N M c epoch rs+8) (s₁.size+growth c epoch rs) ∧
      Progress c post m b epoch (Stream.inserted c epoch rs) fb q frame s₁ t .nil := by
  obtain ⟨u,init_,same,cursor⟩ := Renew.init s₁ root_
  have before : Endpoint c m u.heap frame epoch fb q (s₁.reg (high 2)) := by rw [same.heap];exact old
  have d := init_degree init_
  obtain ⟨dst,post,b,last,fin⟩ := loop_runs limit compareTime before cursor current_ input room
    (d.trans degree_) positive onSplit
  have run := Routine.seq_runs (high 6) init_ last
  have size : u.size=s₁.size := congrArg (fun h => h.keys.card) same.heap
  have pins : Pins s₁ u := ⟨same.kept _ (by decide),same.kept _ (by decide)⟩
  exact ⟨dst,post,b,run.mono (by omega) (by omega),fin.state,fin.resume,fin.cursor,pins.trans fin.pins,
    fin.degree_.trans d,fin.assets,by rw [←same.heap];exact fin.descriptors,fin.previous⟩

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
