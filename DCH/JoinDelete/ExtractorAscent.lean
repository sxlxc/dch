module

public import DCH.JoinDelete.ExtractorSplice
import Mathlib.Tactic

/-! A physical leaf removal and a parent Replace in the same 16-register execution. Charge the two searches through links, the splice, the release, and the public report to one potential. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

variable {outer : List Cell} {owner : ℕ} {live : Point → Bool} {m n : Mem}
  {xs : List Point} {sibling : Node Cache} {time units : ℕ} {left : PhysicalStep Cache}

local notation "leaf_" => (Node.leaf (σ:=Cache) xs)
local notation "src_" => (inputsAt true xs.toFinset sibling.store)
local notation "right_" => (CheckedRun.atForm publicOps live Form.leaf)
local notation "old_" => (TraversalState.mk (Node.fork sibling leaf_ s loc) time units)
local notation "delta_" => (newlyVisible (TraversalState.store old_) (Finset.erase (TraversalState.store old_) p))

theorem Placed.upward
    (init : Placed D outer owner m.heap dir s src_ loc)
    (parentChain : Chain m.heap 1 outer) (canonical : xs=UpperChain xs.toFinset)
    (apart : Disjoint xs.toFinset sibling.store) (vis : p∈(src_).visible)
    (ptr : m.reg 0=.ptr (D.base p)) :
    ∃(n : Mem) (t : TraversalState Cache) (ans : CallResult Cache) (next : LocatorTable) (cost : ℕ),
      firstErase.Runs m n cost (m.size+3*xs.toFinset.card+sibling.store.card) ∧
      PathRun publicOps left right_ old_ p
        ⟨.fork sibling t.tree ans.state next,time+ans.time,units+1+(1+ans.output.length)⟩ delta_ ∧
      t.store=xs.toFinset.erase p ∧
      Transfer D n.heap delta_ (n.reg 0) next (fun k =>
        Paired D dir k ans.state (inputsAt true t.store sibling.store) next) ∧
      Paired D dir n.heap ans.state (inputsAt true t.store sibling.store) next ∧
      (∃u v : Local,v.heap=n.heap ∧ Response Zig.algorithm D dir u v s src_ loc true p [] ans next) ∧
      ans.output=(delta_).map next.locate ∧
      cost+credit_ ans.state≤credit_ s+(billed_+2056)*(1+(delta_).length) := by
  obtain ⟨x,j,link,pt,own,call⟩ := init.child parentChain vis live time units m.size
  have eq : (src_).right=xs := canonical.symm
  rw [eq] at call
  have leafvis : p∈UpperChain xs.toFinset := by
    rw [←canonical,←eq,←init.right];exact vis
  have owns := upperVertices_subset _ (mem_upperChain.mp leafvis)
  have hit : p∈UpperChain (xs.toFinset∪sibling.store) := inputsAt_visible .. ▸ vis
  obtain ⟨reg,l,r,A,B,es,out,names,ready,_⟩ := init.rows
  obtain ⟨tag,read_,select_⟩ := ForkPath.direction ready apart leafvis
  rw [←names] at read_
  have prepare := locateSlot_exec link (by rw [pt];exact ptr)
  let a := m.put 2 (.ptr x.addr)
  have arg : a.reg 0=.ptr (D.base p) := by simp [a,Store.put,ptr]
  have handle : FingerTree.Code.read a.heap x.addr 3=some (.ptr (loc.locate p)) := pt ▸ link.handle
  obtain ⟨n,t,ans,next,go,mon,path,del,packet,slot,resident,trace,⟨u,v,same,edit,_⟩,rest⟩ :=
    descend (Q:=fun _ => leaf) (live:=live) (cap:=m.size) a true left right_ leaf_ sibling
      time units s loc p owner j x.addr dir tag apart hit owns arg (by simp [a,Store.put]) le_rfl
      handle read_ select_ own link.leaf init.reserve (fun _ h => h) call
  obtain ⟨erased,elapsed,steps,empty⟩ := leaf_trace (live:=live) (a:=⟨leaf_,time,units⟩) (b:=t) (p:=p)
    (L:=newlyVisible xs.toFinset t.store) trace canonical
  change t.store=xs.toFinset.erase p at erased
  change newlyVisible xs.toFinset t.store=[] at empty
  have union_ : t.store∪sibling.store=(old_).store.erase p := by
    rw [erased]
    have away := Finset.disjoint_left.mp apart owns
    ext q
    by_cases qp : q=p
    · simp [qp,away]
    · simp [TraversalState.store,Node.store,qp,or_comm]
  rw [show newlyVisible (leaf_).store t.store=[] from empty] at edit path go
  rw [union_] at packet path
  have report : (src_).report ((src_).replace true p [])=delta_ := by
    obtain ⟨legal,update⟩ := (show Removal live xs.toFinset t.store p from
      ⟨by rw [erased];exact Finset.erase_subset ..,by simp [erased],
        fun q h ne _ => by rw [erased];exact Finset.mem_erase.mpr ⟨ne,h⟩⟩).legal_call true hit owns
    rw [empty] at update
    rw [update,Inputs.report,inputsAt_visible,inputsAt_visible,union_]
    simp [newlyVisible,TraversalState.store,Node.store,Finset.union_comm]
  have work := edit.work
  simp only [Node.store] at work
  rw [report] at work
  have ordered := edit.ordered.trans (congrArg (List.map next.locate) report)
  have length : ans.output.length=(delta_).length := by rw [ordered,List.length_map]
  have run := Routine.seq_runs 0 (locateSlot.sound 0 prepare).1 go
  refine ⟨n,t,ans,next,_,run.mono le_rfl (max_le (by omega) le_rfl),?_,erased,packet,resident,
    ⟨u,v,same,edit⟩,ordered,?_⟩
  · simpa only [forkAt,↓reduceIte,elapsed,steps,List.length_nil,Nat.add_zero] using path
  · rw [show locateSlot.cost=4 by rfl]
    simp only [ForkPath.clock,unitCost,elapsed,steps,Nat.mul_add,List.length_nil,Nat.add_zero,
      Nat.add_mul,Nat.mul_one] at work ⊢
    omega

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
