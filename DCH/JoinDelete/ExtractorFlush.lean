module

public import DCH.JoinDelete.ExtractorReturning
import Mathlib.Tactic

/-! Delete a point after rebuilding and finish the entire live return interval, from the base to the packet supplied to the next parent. The measured cost includes the guarded scan and the fresh packet. -/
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

variable {live : Point → Bool} {pre post : List Cell} {pivot : Cell} {root : ℕ}
  {m n : Mem} {c sibling : Node Cache} {time units : ℕ} {left right : PhysicalStep Cache}
  {childNode below cap : ℕ} {tag : Word} {Q : Bool → Routine 16 9}
  {S T : Finset Point} {k : Storage}

variable {owner : ℕ} {z : TraversalState Cache} {forest : Storage → TraversalState Cache → Prop}
  {outer : List Cell} {E : Routine 16 9}

def throughReport (send : Bool) (E : Routine 16 9) : Routine 16 9 :=
  .seq 0 beginDelete (finishMode send E)


structure Header (forest : Storage → TraversalState Cache → Prop) (h : Storage)
    (root owner child : ℕ) (S : Finset Point) : Prop where
  left : FingerTree.Code.read h root 3=some (.ptr child)
  right : FingerTree.Code.read h root 4=some (.ptr owner)
  count : FingerTree.Code.read h child 2=some (.scalar (UpperChain S).length)
  allocated : ∀k b,forest k b → child∈k.keys
  different : child≠root
  distinct : child≠owner

def Flushed (forest : Storage → TraversalState Cache → Prop) (D : Physical.Directory) (live : Point → Bool) (left : PhysicalStep Cache)
    (root owner : ℕ) (outer : List Cell) (m : Mem) (z : TraversalState Cache) (p : Point)
    (send : Bool) (E : Routine 16 9) : Prop :=
  let delta := newlyVisible z.store (z.store.erase p)
  let step := PathRun publicOps left (CheckedRun.atForm publicOps live .leaf)
  ∃(n : Mem) (b : TraversalState Cache) (ticks : ℕ)
    (sib t : Node Cache) (xs : List Point) (cm : Cache) (tab : LocatorTable)
    (dir : ℕ) (ans : CallResult Cache) (next : LocatorTable)
    (pre post : List Cell) (v : Cell) (k : Storage),
    outer=pre++v::post ∧ v.point=p ∧ z.tree=.fork sib (.leaf xs) cm tab ∧
    b.tree=.fork sib t ans.state next ∧ t.store=xs.toFinset.erase p ∧ b.store=z.store.erase p ∧
    (throughReport send E).Runs m n ticks (m.size+4*z.store.card) ∧
    ticks+58≤ForkPath.clock b-ForkPath.clock z ∧
    step z p b delta ∧ (∃visits deaths generated,CleanRun step live b delta [] b delta.reverse visits deaths generated) ∧
    Removal live z.store b.store p ∧ Active D root pre post v k b ∧
    Extends k n.heap ∧ n.reg 2=.ptr v.addr ∧ n.reg 12=.ptr root ∧
    (send=true → Packet D n.heap delta (n.reg 0) ∧ PacketCopy.FreshPacket D k n.heap delta (n.reg 0)) ∧
    n.size=k.keys.card+(if send then delta.length else 0) ∧
    Paired D dir k ans.state (inputsAt true t.store sib.store) next ∧
    Paired D dir n.heap ans.state (inputsAt true t.store sib.store) next ∧
    (∃u w : Local,Response Zig.algorithm D dir u w cm (inputsAt true xs.toFinset sib.store)
      tab true p [] ans next) ∧ ans.output=delta.map next.locate ∧
    (∀child,Header forest m.heap root owner child sib.store →
      Counts n.heap root child owner sib.store t.store) ∧
    ticks+credit_ ans.state≤credit_ cm+(billed_+2093)*(1+delta.length)

theorem Origin.flushed (send : Bool) (site : Origin D root owner outer forest m.heap z)
    (child : ∀k b,forest k b → LowerTree D live root owner k b.store)
    (initialCount : FingerTree.Code.read m.heap owner 2=some (.scalar outer.length))
    (hit : p∈UpperChain z.store) (arg : m.reg 0=.ptr (D.base p))
    (living : ∀q∈newlyVisible z.store (z.store.erase p),live q=true) :
    Flushed forest D live left root owner outer m z p send E := by
  obtain ⟨pre,post,v,rfl,rfl,n,b,ticks,sib,xs,cm,tab,dir,ans,next,tree,after,run,budget,
    posted,_,cache,away,measures,member,freeBefore,⟨t,newTree,store⟩,edit,ordered,_,fee⟩ :=
    site.at_point (left:=left) child initialCount hit arg
  have order : UpperChain z.store=pre.map Cell.point++v.point::post.map Cell.point := by
    rw [←site.displayed,List.map_append,List.map_cons]
  obtain ⟨j,finish,size,trace,paired,packet,slot,node,k,sizeK,keep,ext,held,active,fresh⟩ :=
    finish_living (E:=E) send posted order cache away (by rw [after];exact living)
  have step := posted.step_
  rw [after] at step trace finish size packet fresh
  rw [←store] at held paired
  have reported := Routine.seq_runs 0 run finish
  have len : (newlyVisible z.store (z.store.erase v.point)).length≤z.store.card := by
    rw [newlyVisible_length]
    exact Finset.card_le_card fun _ h => Finset.mem_of_mem_erase
      (upperVertices_subset _ (mem_vertexFinset.mp (Finset.mem_sdiff.mp h).1))
  have counts (child : ℕ) (head_ : Header forest m.heap root owner child sib.store) : Counts j.heap root child owner sib.store t.store := by
    obtain ⟨left_,right_,under⟩ := measures.sibling _ ⟨head_.left,head_.right,head_.count,
      freeBefore child head_.allocated,head_.different,head_.distinct⟩
    have current : b.store=sib.store∪t.store := by rw [TraversalState.store,newTree];rfl
    have count := active.count
    rw [current] at count
    refine ⟨SourceSplice.Extends.read ext ((keep root 3 (by decide) (by decide)).trans left_),
      SourceSplice.Extends.read ext ((keep root 4 (by decide) (by decide)).trans right_),
      SourceSplice.Extends.read ext ((keep child 2 (by decide) (by decide)).trans under),
      ?_,SourceSplice.Extends.read ext count⟩
    rw [store,Finset.card_erase_of_mem member]
    exact SourceSplice.Extends.read ext ((keep _ 2 (by decide) (by decide)).trans measures.count)
  unfold Flushed
  dsimp only
  refine ⟨j,b,_,sib,t,xs,cm,tab,dir,ans,next,pre,post,v,k,rfl,rfl,tree,newTree,store,after,
    reported.mono le_rfl ?_,?_,step,trace,posted.removed,active,ext,slot,node,
    fun h => ⟨packet h,fresh h⟩,?_,held,paired,edit,ordered,counts,?_⟩
  · have bound := run.output_size
    split <;> omega
  · omega
  · rw [sizeK,size];split <;> omega
  · simp only [Nat.add_mul] at fee ⊢;omega

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
