module

public import DCH.Hull.ChartBucketRisePatchProbeDriver
import Mathlib.Tactic

/-! Execute the loaded publication with the actual linked command dispatcher. Every test, search, split, allocation, release, repair and cursor update is included in the elapsed time. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter.InPlace
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys hiding Report
open Growth.Epoch (slot slot_ne)
open Growth.Epoch.Journal (Driver State one)
open Merger.Physical.BridgeCode (Script Atom ops)
open Batch (atExtra Extras)
open scoped Classical

variable {K : ℕ} {c : Config} {idx : Epoch} {q own frame after : Rows 6} {fb : Row} {m b : Fleet}
    {ids : List ℕ} {ticket : Point→ℕ} {N M k : ℕ} {rs : List Report}
    {tree : Sentinels.Symbolic.Tree (k+1)}

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {j : ℕ}



open Kinetic (degree)
open Seek.Up.Flat (Local Retained)
open Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort
  (degreeSlot Allows bill amount capacity)
open Sentinels.Symbolic (endpoints)
variable {post : Config} {e : Extras} {time : ℕ} {s t : Work K}
local notation "IP" => Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published



namespace Expanded
open Seek.Up.Flat.Rise (width_)
open Seek.Up.Flat.Rise.Adapter (L Program)
open Seek.Up.Flat.Rise.Adapter.Probe (accepts)
local notation "PP" => Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Seek.Up.Flat.Rise.past
local notation "ProbeRate" => Seek.Up.Flat.Rise.Adapter.Probe.rate

variable {src dst : Wide K} {extra e₀ : Fin width_→Word}


open Perturb Filter
variable {src₀ dst₀ : Mem}


set_option maxRecDepth 4096 in
theorem command_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (state : State hs baseHeap j) (decode : c.point=state.book.decode)
    (tags : c.tag=state.book.tag) (level : c.exponent=j)
    (cursor : Fin K) (erase : Routine (9+(width+W K)) 6)
    (s : Wide K) (flag : (driver cursor erase).Guard s)
    (old : Endpoint c m s.heap frame idx fb q (s.extra (operand (W K) 2))) (large : 256≤j)
    (root_ : s.extra (operand (W K) 1)=c.root)
    {i : ℕ} {row : Driver.Row} (ptr : s.extra (callerLane cursor)=.ptr i)
    (rd : s.heap.lookup i=some row) (tag : row 1=.nil)
    (logical : Stream.Legal c idx ids state.book.tag rs)
    (lines : Packet.LineStack c q (row 2) ids.reverse)
    (born : Stream.Input c q fb state.book.tag (row 3) rs)
    (room : accepts c idx ids state.book.tag rs)
    (degree_ : s.extra (degreeLane (W K))=.scalar ((degree j:ℕ):ℝ)) :
    let G := driver cursor erase
    let cmd := Sentinels.Symbolic.Call.publish ids rs
    let out := one state idx cmd
    ∃t post b e time,
      (G.callee cmd).Runs (G.loaded s i row) t (time+5) (s.size+(time+5)) ∧
      (Routine.seq (port 0) (G.fetch.code (port 0)) G.dispatch).Runs
        s t (time+5+14) (s.size+(time+5)) ∧
      Saved (G.loaded s i row) t ∧
      t.reg (port 5)=.ptr i ∧ t.extra G.cursor=row 0 ∧
      t.extra (degreeLane (W K))=s.extra (degreeLane (W K)) ∧
      t.extra (operand (W K) 1)=post.root ∧
      PP N M c post idx q frame fb ids state.book.tag rs m b e
        (localStore (launch (G.loaded s i row))) (localStore t) time ∧
      Endpoint (atExtra post e) b t.heap frame out.ret.data fb q (t.extra (operand (W K) 2)) ∧
      Layer mutableBase j out.ret.data state.book.tag (Arena.project (PairPage.mask t.heap frame.keys)) post.root ∧
      ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c idx η ids state.book.tag rs,Split.Separated p.old →
        time+5+(atExtra post e).potential b out.ret.data+ProbeClock M c p.past≤
          c.potential m idx+allowance M post idx ids state.book.tag rs+multiplier N M*out.time+
          ProbeClock M c (ProbePast p (endpoints rs)) := by
  let G := driver cursor erase
  let cmd := Sentinels.Symbolic.Call.publish ids rs
  have big : 256≤c.exponent := level ▸ large
  obtain ⟨heap,regs,_,_,_,a,b,addr⟩ := G.loaded_ports s i row
  have keep (r) : (G.loaded s i row).extra (operand (W K) r)=s.extra (operand (W K) r) := by
    rw [regs];exact Function.update_of_ne (separated r (Fin.natAdd width_ cursor)) ..
  have spare : (G.loaded s i row).extra (degreeLane (W K))=s.extra (degreeLane (W K)) := by
    rw [regs];exact Function.update_of_ne (away (Fin.natAdd width_ cursor)) ..
  rw [←a] at lines
  rw [←b] at born
  rw [←keep] at old root_
  have d : (G.loaded s i row).extra (degreeLane (W K))=.scalar ((degree c.exponent:ℕ):ℝ) := by
    rw [spare,degree_,level]
  obtain ⟨t,post,f,e,time,call,same,degrees,result⟩ :=
    program_runs limit compareTime big (G.loaded s i row) old root_ lines born logical room d
  have fetched := G.fetch_runs s ptr rd
  have branch : decide (row 1=.nil)=Driver.kind cmd := by simp [tag,cmd,Driver.kind]
  have dispatch := G.dispatch_runs flag branch call
  have start := Routine.seq_runs (port 0) fetched dispatch
  have edit := result.edit
  rw [project state (result.resume.point.trans decode) (result.resume.tag.trans tags)
    (result.resume.exponent.trans level)] at edit
  refine ⟨t,post,f,e,time,call,start.mono (by omega) (max_le (Nat.le_add_right ..) le_rfl),same,
    (same.public_ 5).trans addr,?_,degrees.trans spare,result.root_,result,edit,?_,
    charged state decode tags level result⟩
  · change t.extra (callerLane cursor)=_
    rw [same.caller,regs]
    exact Function.update_self ..
  · have layer := edit.archive.index.layer
    change Layer mutableBase post.exponent (one state idx (.publish ids rs)).ret.data post.tag
      (Arena.project (PairPage.mask t.heap frame.keys)) post.root at layer
    rw [result.resume.exponent,result.resume.tag,level,tags] at layer
    exact layer

end Expanded
end DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter.InPlace
