module

public import DCH.JoinDelete.ExtractorFollow
import Mathlib.Tactic

/-! The exact post-deletion counts select the extractor branch. Both continuations start at the result of the same measured call. -/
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

variable {owner child : ℕ} {z : TraversalState Cache} {forest : Storage → TraversalState Cache → Prop}
  {outer : List Cell} {E R : Routine 16 9} {send : Bool}
  {sib : Node Cache} {xs : List Point} {tab : LocatorTable}

def checkedFirst (send : Bool) (E R : Routine 16 9) :=
  Routine.seq 0 (throughReport send E) (gate R)

def Decision (D : Physical.Directory) (live : Point → Bool) (left : PhysicalStep Cache)
    (root owner child : ℕ) (outer : List Cell) (m : Mem) (z : TraversalState Cache)
    (sib : Node Cache) (xs : List Point) (s : Cache) (tab : LocatorTable) (p : Point)
    (send : Bool) (E : Routine 16 9) : Prop :=
  let T := xs.toFinset.erase p
  let delta := newlyVisible z.store (z.store.erase p)
  let cap := m.size+4*z.store.card
  ∃ (n : Mem) (b : TraversalState Cache) (ticks dir : ℕ)
      (ans : CallResult Cache) (next : LocatorTable) (pre post : List Cell) (v : Cell) (k : Storage),
    (throughReport send E).Runs m n ticks cap ∧ b.store=z.store.erase p ∧
    Counts n.heap root child owner sib.store T ∧ n.reg 12=.ptr root ∧
    outer=pre++v::post ∧ v.point=p ∧ Active D root pre post v k b ∧
    Extends k n.heap ∧ n.reg 2=.ptr v.addr ∧
    (send=true → Packet D n.heap delta (n.reg 0) ∧ PacketCopy.FreshPacket D k n.heap delta (n.reg 0)) ∧
    Paired D dir k ans.state (inputsAt true T sib.store) next ∧
    Paired D dir n.heap ans.state (inputsAt true T sib.store) next ∧
    (∃u w : Local,Response Zig.algorithm D dir u w s (inputsAt true xs.toFinset sib.store)
      tab true p [] ans next) ∧ ans.output=delta.map next.locate ∧
    (Comparison.less 5 7).target (loaded n child owner sib.store T)=
      some (decide (needsExtraction sib.store T)) ∧
    (∀ (R : Routine 16 9) (f : Form),¬ needsExtraction sib.store T →
      (checkedFirst send E R).Runs m (loaded n child owner sib.store T) (ticks+21) cap ∧
      CheckedRun publicOps live (.branch true f .leaf) left (CheckedRun.atForm publicOps live .leaf) z p b delta) ∧
    (∀ (R : Routine 16 9) (y : Mem) (time space : ℕ),needsExtraction sib.store T →
      R.Runs (loaded n child owner sib.store T) y time space →
      (checkedFirst send E R).Runs m y (ticks+21+time) (max cap space)) ∧
    ticks+21+credit_ ans.state≤credit_ s+(billed_+2114)*(1+delta.length)

theorem Flushed.decision (call : Flushed forest D live left root owner outer m z p send E)
    (before : z.tree=.fork sib (.leaf xs) s tab)
    (header : Header forest m.heap root owner child sib.store) :
    Decision D live left root owner child outer m z sib xs s tab p send E := by
  obtain ⟨n,b,ticks,sib',t,ys,cm,names,dir,ans,next,pre,post,v,k,split,point,orig,
    tree,store,after,run,_,step,⟨d,e,g,scan⟩,_,active,ext,slot,node,packet,_,held,paired,edit,ordered,get,fee⟩ := call
  rw [before] at orig
  cases orig
  have counts := get child header
  rw [store] at held paired counts
  refine ⟨n,b,ticks,dir,ans,next,pre,post,v,k,run,after,counts,node,split,point,active,ext,slot,packet,
    held,paired,edit,ordered,(operands_exec n node counts).2,?_,?_,?_⟩
  · intro R f settled
    have stay := keep_runs R n node counts settled
    refine ⟨(Routine.seq_runs 0 run stay).mono (by omega) (max_le le_rfl run.output_size),
      .finish step scan (.keep ?_)⟩
    rw [tree]
    simpa only [Form.Needs,store] using settled
  · intro R y time space need rebuild
    have next_ := rebuild_runs R n y node counts need rebuild
    exact (Routine.seq_runs 0 run next_).mono (by omega)
      (max_le (le_max_left ..) (max_le (run.output_size.trans (le_max_left ..)) (le_max_right ..)))
  · simp only [Nat.add_mul] at fee ⊢;omega

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
