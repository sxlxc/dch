module

public import DCH.JoinDelete.ExtractorRouteReplace
import Mathlib.Tactic

/-! The fork launches both certificate books and publishes the actual slots in its threaded hull. The public peak excludes the incoming caller frame. -/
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

def firstBook (I : Inputs) (a : CallResult ResidentState) :=
  Merger.Physical.PaperReplace.Direct.Symbolic.table a.state.base (Tie.Book.first I)

def launch {k xs} (start : Init.Primed h k D I dir xs) (a : CallResult ResidentState) :=
  opened I a (names (initial start) (firstBook I a))


variable {X Y : Finset Point} {m n : Mem} {node N : ℕ} {out A B : List Cell}
  {start : Init.Primed m.heap n.heap D (inputsAt false X Y) dir out}
local notation "arg_" => inputsAt false X Y
local notation "post_" => (Port.Store.mk a.state fields)
local notation "book₀" => firstBook arg_ a
local notation "begin_" => (initial start)
local notation "built_" => Port.Built D m n node dir l r X Y N out start a fields
local notation "opened_" => launch start a

theorem start_ready (c : built_) :
    Ready D m.heap dir start.l start.r begin_ post_ book₀ :=
  ⟨c.session,c.routed⟩

theorem start_report (c : built_) :
    (opened_).output=(arg_).visible.map (locate start.entries) := by
  obtain ⟨_,out,_⟩ := Books.create_correct start.ready.legal c.manager
  change a.output.map (names begin_ book₀)=_
  rw [out,List.map_map]
  exact List.map_congr_left (start_ready c).agree

theorem start_time (c : built_) :
    (opened_).time=Port.cost N a ∧ m.size+(opened_).peak=Port.launchPeak m N a := by
  change (Port.cost (RimDelete.count arg_) a=_) ∧ _
  rw [←c.amount]
  refine ⟨rfl,?_⟩
  simp only [launch,opened,Handle.make,Port.launchPeak,RimDelete.count,Nat.add_assoc]

theorem start_packet (c : built_) :
    Transfer D n.heap (arg_).visible (head out) (named begin_ post_ book₀)
      (fun k => layout (opened_).state arg_ (named begin_ post_ book₀) ∧
        Stored D dir start.l start.r start.a start.b arg_ (locate start.entries) k) := by
  exact ⟨start.retained.heap,out,⟨(start_ready c).represented,start.stored⟩,start.after_,rfl,
    c.hull.chain,c.hull.points.trans (inputsAt_visible _ _ _).symm,
    fun q hq => ⟨c.hull.handles q hq,start.locators q hq⟩,start.output⟩

structure Created (D : Physical.Directory) (m n : Mem) (node dir l r : ℕ)
    (X Y : Finset Point) (N : ℕ) (out : List Cell)
    (start : Init.Primed m.heap n.heap D (inputsAt false X Y) dir out)
    (a : CallResult ResidentState) (fields : Port.Table a.state) (ans : CallResult Cache) : Prop where
  execution : Port.Built D m n node dir l r X Y N out start a fields
  publicRun : ops.create (UpperChain X) (UpperChain Y) ans
  returned : ans.state=cache (initial start) ⟨a.state,fields⟩ (firstBook (inputsAt false X Y) a)
  fresh : Ready D m.heap dir start.l start.r (initial start) ⟨a.state,fields⟩
    (firstBook (inputsAt false X Y) a)
  ordered : ans.output=(inputsAt false X Y).visible.map (locate start.entries)
  physical : ans.output.map (peek n.heap)=(inputsAt false X Y).visible.map some
  packet : Transfer D n.heap (inputsAt false X Y).visible (head out)
    (named (initial start) ⟨a.state,fields⟩ (firstBook (inputsAt false X Y) a))
    (fun k => layout ans.state (inputsAt false X Y)
      (named (initial start) ⟨a.state,fields⟩ (firstBook (inputsAt false X Y) a)) ∧
      Stored D dir start.l start.r start.a start.b (inputsAt false X Y) (locate start.entries) k)
  elapsed : ans.time=Port.cost N a
  peak : m.size+ans.peak=Port.launchPeak m N a
  work : ans.time+credit ans.state≤Port.totalRate Books.rate*(1+N)
  space : ans.peak≤Port.enlarge Books.rate*(1+N)
  live : ops.space ans.state≤cap_*(1+N)

theorem built (c : built_) : Created D m n node dir l r X Y N out start a fields opened_ := by
  have timing := start_time c
  refine ⟨c,⟨a,names begin_ book₀,c.manager,rfl⟩,rfl,start_ready c,start_report c,?_,
    start_packet c,timing.1,timing.2,?_,?_,?_⟩
  · rw [start_report c,List.map_map]
    exact List.map_congr_left (Session.resident c.session).1.valid
  · rw [timing.1]; exact c.paid.1
  · exact Nat.le_of_add_le_add_left (timing.2.le.trans c.paid.2)
  · rw [←c.amount, RimDelete.count,←Nat.add_assoc]
    exact (start_ready c).live

theorem create (m : Mem) (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (left : JoinVisibility.HullList D m.heap X A) (right : JoinVisibility.HullList D m.heap Y B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (dis : Merger.Physical.BridgeCode.exclusive arg_) :
    ∃n node dir out start a fields ans,
      Created D m n node dir l r X Y (A.length+B.length) out start a fields ans := by
  have ok : (arg_).Legal := by simp [Inputs.Legal,inputsAt]
  obtain ⟨a,manager⟩ := Books.create_total ok
  obtain ⟨n,node,dir,out,start,fields,c⟩ :=
    Port.build m lhs rhs left right leftReg rightReg dis manager
  exact ⟨n,node,dir,out,start,a,fields,_,built c⟩

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
