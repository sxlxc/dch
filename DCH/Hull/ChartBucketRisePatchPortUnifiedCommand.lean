module

public import DCH.Hull.ChartBucketRisePatchPortUnifiedRun
public import DCH.Hull.ChartBucketRenewCommand
import Mathlib.Tactic

/-! The same driver executes the initial and all subsequent fitting publications. Both command fetch and branch time enter the bound. -/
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

namespace Unified
open Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort (firstPublish firstPublish_runs)
variable {h : Rows 6} {w : Word} {r : Report}

set_option maxRecDepth 4096 in
theorem command_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (state : Growth.Epoch.Journal.State hs baseHeap j) (decode : c.point=state.book.decode)
    (tags : c.tag=state.book.tag) (level : c.exponent=j)
    (onSplit : Local) (cursor : Fin K) (erase : Routine (9+(width+K)) 6)
    (s : Work K) (flag : (machine onSplit cursor erase).Guard s)
    (old : Available c m s.heap frame idx fb q (s.extra (operand K 2))) (large : 256≤j)
    (root_ : s.extra (operand K 1)=c.root)
    {i : ℕ} {row : Driver.Row} (ptr : s.extra (Fin.natAdd width cursor)=.ptr i)
    (rd : s.heap.lookup i=some row) (tag : row 1=.nil)
    (logical : Stream.Legal c idx ids state.book.tag rs)
    (lines : Packet.LineStack c q (row 2) ids.reverse)
    (born : Stream.Input c q fb state.book.tag (row 3) rs)
    (room : Accepts c idx rs)
    (degree_ : s.extra (degreeLane K)=.scalar ((degree j:ℕ):ℝ)) :
    let G := machine onSplit cursor erase
    let cmd := Sentinels.Symbolic.Call.publish ids rs
    let out := one state idx cmd
    ∃t post b e time,
      (G.callee cmd).Runs (G.loaded s i row) t (amount N M c idx rs time+6)
        (capacity c idx frame s.size ids rs) ∧
      (Routine.seq (port 0) (G.fetch.code (port 0)) G.dispatch).Runs
        s t (amount N M c idx rs time+6+14) (capacity c idx frame s.size ids rs) ∧
      Preserved (G.loaded s i row) t ∧
      t.reg (port 5)=.ptr i ∧ t.extra G.cursor=row 0 ∧
      t.extra (degreeLane K)=s.extra (degreeLane K) ∧
      t.extra (operand K 1)=post.root ∧
      IP N M c post idx q frame fb ids state.book.tag rs m b e
        (localStore (launch (G.loaded s i row))) (localStore t) time ∧
      Endpoint (atExtra post e) b t.heap frame out.ret.data fb q (t.extra (operand K 2)) ∧
      Layer mutableBase j out.ret.data state.book.tag (Arena.project (PairPage.mask t.heap frame.keys)) post.root ∧
      amount N M c idx rs time+6+14+(atExtra post e).potential b out.ret.data≤
        c.potential m idx+allowance M post idx ids state.book.tag rs+(multiplier N M+15)*out.time := by
  let G := machine onSplit cursor erase
  let cmd := Sentinels.Symbolic.Call.publish ids rs
  have big : 256≤c.exponent := level ▸ large
  obtain ⟨heap,regs,zero,_,_,a,b,addr⟩ := G.loaded_ports s i row
  have keep (r) : (G.loaded s i row).extra (operand K r)=s.extra (operand K r) := by
    rw [regs];exact Function.update_of_ne (separated r cursor) ..
  have spare : (G.loaded s i row).extra (degreeLane K)=s.extra (degreeLane K) := by
    rw [regs];exact Function.update_of_ne (away cursor) ..
  rw [←a] at lines
  rw [←b] at born
  rw [←keep] at old root_
  have d : (G.loaded s i row).extra (degreeLane K)=.scalar ((degree c.exponent:ℕ):ℝ) := by
    rw [spare,degree_,level]
  obtain ⟨t,post,f,e,time,call,same,degrees,result⟩ :=
    run_exec limit compareTime big (G.loaded s i row) (zero.trans flag.zero) old root_ lines born logical room d onSplit
  have fetched := G.fetch_runs s ptr rd
  have branch : decide (row 1=.nil)=Driver.kind cmd := by simp [tag,cmd,Driver.kind]
  have dispatch := G.dispatch_runs flag branch call
  have start := Routine.seq_runs (port 0) fetched dispatch
  have bound : s.size≤capacity c idx frame s.size ids rs := call.input_size
  have edit := result.edit
  rw [project state (result.resume.point.trans decode) (result.resume.tag.trans tags)
    (result.resume.exponent.trans level)] at edit
  refine ⟨t,post,f,e,time,call,start.mono (by omega) (max_le bound le_rfl),same,(same.public_ 5).trans addr,?_,
    degrees.trans spare,result.root_,result,edit,?_,?_⟩
  · change t.extra (Fin.natAdd width cursor)=_
    rw [same.caller,regs]
    exact Function.update_self ..
  · have layer := edit.archive.index.layer
    change Layer mutableBase post.exponent (one state idx (.publish ids rs)).ret.data post.tag
      (Arena.project (PairPage.mask t.heap frame.keys)) post.root at layer
    rw [result.resume.exponent,result.resume.tag,level,tags] at layer
    exact layer
  · have base := charged state decode tags level result
    have pos := Nat.mul_le_mul_left 15 (Growth.Epoch.Journal.one_pos state idx (.publish ids rs))
    dsimp only at base
    rw [Nat.add_mul]
    omega



end Unified

end DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter.InPlace
