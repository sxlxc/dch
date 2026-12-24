module

public import DCH.JoinDelete.ExtractorRouteSeries
import Mathlib.Tactic

/-! A single creation and mixed history in the public interface, with both projections and exact time and space accounting. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

open Merger.Physical.PaperReplace.Direct
open Filter
local notation "arena_" => (Ultrafilter.toFilter (Symbolic.Scale.filter Symbolic.Online.scale))
variable {last : Port.Store} {book' : LocatorTable} {jobs : List Request}
  {time high : ℕ} {calls : List (CallResult ResidentState)}
  {c : Specialized.Setting}

variable {X Y : Finset Point} {m n : Mem} {node N : ℕ} {out A B : List Cell}
  {start : Init.Primed m.heap n.heap D (inputsAt false X Y) dir out}
local notation "arg_" => inputsAt false X Y
local notation "post_" => (Port.Store.mk a.state fields)
local notation "book₀" => firstBook arg_ a
local notation "begin_" => (initial start)
local notation "built_" => Port.Built D m n node dir l r X Y N out start a fields
local notation "opened_" => launch start a

/-- One finite projection covers creation and the entire list of
replacements. In particular the public operation in every step is
accounted for exactly once, including when a side alternation is followed
by an empty report. -/
theorem run (m : Mem) (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (left : JoinVisibility.HullList D m.heap X A) (right : JoinVisibility.HullList D m.heap Y B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (dis : Merger.Physical.BridgeCode.exclusive arg_)
    (legal : Zig.Legal D m.heap arg_ jobs) :
    let N := A.length+B.length
    ∃(n : Mem) (node dir : ℕ) (out : List Cell)
      (start : Init.Primed m.heap n.heap D arg_ dir out)
      (a : CallResult ResidentState) (fields : Port.Table a.state)
      (ans : CallResult Cache) (z : History.State) (last : Port.Store) (book' : LocatorTable)
      (c : Specialized.Setting) (x y : Port.Image c) (replies : List (CallResult Cache))
      (time high : ℕ),
      let v := cache z last book'
      let u := jobs.length+RimDelete.packetSize jobs+reportSize replies
      let cost := (replies.map CallResult.time).sum
      Created D m n node dir l r X Y N out start a fields ans ∧
      Port.Launch c D m n node dir l r X Y N out start x ans.time (m.size+ans.peak) ∧
      Series c D m.heap dir start.l start.r (initial start) x ans.state jobs
        z y v replies time high ∧
      Port.phi x=credit ans.state ∧ Port.phi y=credit v ∧
      Ready D m.heap dir start.l start.r z last book' ∧
      layout v z.input (named z last book') ∧ z.input=final arg_ jobs ∧
      z.heap.keys.card+2*jobs.length=n.size+volume arg_ jobs ∧
      replies.length=jobs.length ∧ cost=time ∧
      cost+credit v≤credit ans.state+Port.revised Books.rate*u ∧
      ans.time+cost+credit v≤Port.totalRate Books.rate*(1+N+u) ∧
      ans.time+cost+credit v≤Port.totalRate Books.rate*(1+3*N+3*RimDelete.packetSize jobs) ∧
      max (m.size+ans.peak) high≤m.size+Port.totalSpace Books.rate*(1+N+RimDelete.packetSize jobs) := by
  obtain ⟨n,node,dir,out,start,a,fields,z,last,book',calls,time,high,
    born,exec,valid,good,eq,count,paid,total,room,_⟩ :=
    Port.fork_sequence m lhs rhs left right leftReg rightReg dis legal
  obtain ⟨c,f,g,replies,init,post,trace⟩ := (linked exec).exists
  have ready' : Ready D m.heap dir start.l start.r z last book' := ⟨valid,good⟩
  have started := built born
  obtain ⟨times,len⟩ := trace.account
  have size : units arg_ jobs=jobs.length+RimDelete.packetSize jobs+reportSize replies := trace.size
  refine ⟨n,node,dir,out,start,a,fields,launch start a,z,last,book',c,_,_,replies,time,high,
    started,?_,trace,init,post,ready',ready'.represented,eq,count,len,times,?_,?_,?_,?_⟩
  · rw [started.elapsed,started.peak]; exact born.project f init
  · rw [times,←size];exact exec.paid
  · rw [times,←size,started.elapsed];exact paid
  · rw [times,started.elapsed];exact total
  · rw [started.peak];exact room

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
