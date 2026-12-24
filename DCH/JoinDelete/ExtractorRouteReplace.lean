module

public import DCH.JoinDelete.ExtractorRouteReply
import Mathlib.Tactic

/-! End-to-end replacement through either side from a represented native session. The caller and the finite manager see the same clock and the same ordered report. -/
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

local notation "next_" => successorBook w b book e a
local notation "post_" => (Port.Store.mk a.state fields)
local notation "run_" => Port.Invoked D h dir l r w b book e a fields z u t i
local notation "answer_" => reply w z b book e a

open Merger.Physical.BridgeCode (exclusive)

/-- The manager projection, the native invocation and the public result
share their endpoint, both potential values, the clock and the peak. -/
structure Returned (D : Physical.Directory) (h : Storage) (dir l r : ℕ)
    (w : History.State) (b : Port.Store) (book : LocatorTable)
    (e : Request) (a : CallResult ResidentState) (fields : Port.Table a.state)
    (z : History.State) (u t : Local) (i : ℕ) (ans : CallResult Cache) : Prop where
  executed : Port.Invoked D h dir l r w b book e a fields z u t i
  publicRun : ops.replace (cache w b book) e.side (w.loc e.point) e.packet ans
  returned : ans.state=cache z ⟨a.state,fields⟩ (successorBook w b book e a)
  fresh : Ready D h dir l r z ⟨a.state,fields⟩ (successorBook w b book e a)
  installed : layout ans.state (e.next w.input)
    (named z ⟨a.state,fields⟩ (successorBook w b book e a))
  ordered : ans.output=(e.output w.input).map z.loc
  decoded : ans.output.map (ops.read ans.state)=(e.output w.input).map some
  physical : ans.output.map (peek t.heap)=(e.output w.input).map some
  packet : Transfer D t.heap (e.output w.input) (t.reg 0)
    (named z ⟨a.state,fields⟩ (successorBook w b book e a))
    (fun k => layout ans.state z.input (named z ⟨a.state,fields⟩ (successorBook w b book e a)) ∧
      Stored D dir l r z.a z.b z.input z.loc k)
  kept : ∀q∈w.input.visible,q∈z.input.visible → z.loc q=w.loc q
  work : ans.time+credit ans.state≤credit (cache w b book)+
    Port.revised Books.rate*(1+e.packet.length+(e.output w.input).length)
  space : ans.peak≤cap_*(1+w.input.left.length+w.input.right.length+e.packet.length)
  live : ops.space ans.state≤cap_*(1+z.input.left.length+z.input.right.length)
  projected : ∃(c : Merger.Physical.PaperReplace.Direct.Specialized.Setting)
      (x y : Port.Image c) (k : ℕ),
    Port.Concrete D h dir l r w x book.locate e z y (successorBook w b book e a).locate
      u t i ans.time k ∧
    Port.phi x=credit (cache w b book) ∧ Port.phi y=credit ans.state ∧
    k+Handle.charge w.input=u.size+ans.peak

theorem result (call : run_) : Returned D h dir l r w b book e a fields z u t i answer_ := by
  obtain ⟨_,_,_,_,_,space⟩ := spec.replace_correct _ _ _ (prior call).represented
    _ _ _ call.eligible.edit _ (issued call)
  refine ⟨call,issued call,state_eq call,ready call,?_,ordered call,decoded call,?_,
    packet call,?_,call.time,space,?_,?_⟩
  · rw [state_eq call,←call.update]
    exact (ready call).represented
  · rw [ordered call]; exact call.correct.1
  · exact fun q vis _ => call.changed.stable q (upperVertices_subset _ (mem_upperChain.mp vis))
  · rw [state_eq call];exact (ready call).live
  · obtain ⟨c,⟨x,hx⟩,⟨y,hy⟩⟩ := ((Port.credits b).and (Port.credits post_)).exists
    refine ⟨c,_,_,_,call.concrete x y hx hy,hx,hy,?_⟩
    simp only [reply,edited,Handle.make,cache,Port.peak]
    omega

theorem exclusive_side (dis : exclusive I) (present : p∈I.side d) : p∉I.side (!d) := by
  intro opp
  cases d
  · exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr present) (List.mem_toFinset.mpr opp)
  · exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr opp) (List.mem_toFinset.mpr present)

/-- The caller passes an external slot and a packet head. It need not
supply an execution, the output interval, or a manager certificate. -/
theorem replace (ok : Ready D h dir l r w b book)
    (edit : LegalReplace w.input e.side e.point e.packet)
    (dis : exclusive (e.next w.input)) (packet_ : Packet D h e.packet e.head)
    (entry : Published w.heap dir l r w.a w.b w.input w.loc e.point i)
    (slot : u.reg 0=.ptr i) (head : u.reg 1=e.head) (heap : u.heap=w.heap) :
    ∃a fields z t ans,Returned D h dir l r w b book e a fields z u t i ans := by
  obtain ⟨a,exec⟩ := Books.replace_total ok.routing.ready edit
  have eligible : Zig.Accepted e D h w.input :=
    ⟨packet_,edit,exclusive_side ok.routing.disjoint edit.present,dis⟩
  obtain ⟨fields,z,t,call⟩ := Port.invoke ok.physical ok.routing eligible entry slot head heap exec
  exact ⟨a,fields,z,t,_,result call⟩

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
