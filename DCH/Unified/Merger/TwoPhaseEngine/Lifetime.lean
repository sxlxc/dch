module
public import DCH.Unified.Merger.TwoPhaseEngine.Ranked
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

namespace Ranked
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open TaggedLane ColumnRay

def buildRoutine := embed (.seq 27 (Splitter.buildInit.toRoutine 27) collectNodes)
def buildRate := C_col_build + rate_col*C_col_phi + 3*sizeRate

variable {s : State} {pre vs post lane : List Loc} {j : PointerBridgeSearch.Links}

theorem buildRoutine_runs (path : Tagged s.heap lane j) (eq : lane = pre ++ vs ++ post)
    (ptr : (low s).reg 31 = after (vs ++ post)) (stop : (low s).reg 30 = after post) :
    ∃ t h q k, buildRoutine.Runs s t k (s.size+C_col_space*(1+vs.length)) ∧
      Split t.heap h s.heap ∧ saved t = saved s ∧
      Rep ((low t).reg 0) ((low t).reg 24) ((low t).reg 25) (entriesFrom 0 vs) q h ∧
      k + reserve vs.length q ≤ buildRate*(1+vs.length) := by
  let u := ((((((low s).put 0 .nil).put 24 .nil).put 25 .nil).put 26 (.scalar 0)).put 27 .nil).put 28 (.scalar 1)
  have init : (Splitter.buildInit.toRoutine 27).Runs (low s) u 11 s.size :=
    (Step.sound _ _ (by simp [Splitter.buildInit,Step.seqList,Step.exec,u])).1
  have a : Splitter.OpenTreeRep u [] 0 ∅ s.heap := by
    refine ⟨?_,by simp [u,Store.put,low,color,Splitter.ClosedTree.base,Store.base],
      fun _ m _ => Finmap.notMem_empty m,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [u,Store.put,Splitter.firstPtr,Splitter.lastPtr,optPtr]
    exact .empty
  obtain ⟨v,ys,q,h,k,run,o,e,cost⟩ := collectNodes_runs a path eq ptr stop (by simp)
  obtain ⟨t,go,out,bank⟩ := embed_runs (s:=s) (Routine.seq_runs 27 init run)
  have model : Model (v.reg 0) ys q h := by
    have sh := o.shape
    generalize v.reg 0 = r at sh ⊢
    cases sh with
    | empty => exact .inl ⟨rfl,rfl,rfl,rfl⟩
    | live hm => exact .inr ⟨_,rfl,hm⟩
  have hp : q ≤ C_pot_ins*q := Nat.le_mul_of_pos_left _ (by unfold C_pot_ins K_split;omega)
  have lim : 11+1+k+q ≤ C_col_build*(1+vs.length) := by
    rw [C_col_build,Nat.mul_add,Nat.add_mul _ 13 vs.length]
    rw [Nat.add_mul _ 8] at cost
    omega
  refine ⟨t,h,q,_,go.mono le_rfl ?_,⟨(congrArg Store.heap out).trans o.heap,o.disj⟩,bank,?_,?_⟩
  · change max s.size (s.size + 2 * (0 + vs.length) + 1) ≤ _
    unfold C_col_space;omega
  · rw [out,o.left,o.right]
    have rep := model.toRep
    rw [e] at rep
    simpa only [entries,List.map_nil,List.length_nil,List.nil_append,endWord,List.head?_map,
      List.getLast?_map,Splitter.firstPtr,Splitter.lastPtr,ite_true,Bool.false_eq_true,ite_false] using rep
  have pot : q ≤ C_col_phi*(1+vs.length) := by unfold C_col_phi;omega
  have credit := Nat.mul_le_mul_left rate_col pot
  have size := reserve_linear vs.length q
  rw [←Nat.mul_assoc] at credit
  rw [buildRate,Nat.add_mul,Nat.add_mul,Nat.mul_add (3*sizeRate)]
  omega

def lifetime : Machine := .seq (port 27) buildRoutine releaseColumnTreeRoutine

theorem lifetime_runs (path : Tagged s.heap lane j) (eq : lane = pre ++ vs ++ post)
    (ptr : (low s).reg 31 = after (vs ++ post)) (stop : (low s).reg 30 = after post) :
    ∃ t k, lifetime.Runs s t k (s.size+C_col_space*(1+vs.length)) ∧
      Hardware.Audited lifetime s t k (s.size+C_col_space*(1+vs.length)) ∧
      t.heap = s.heap ∧ k ≤ (buildRate+1+C_col_free)*(1+vs.length) := by
  obtain ⟨u,h,q,k,build,part,_,tree,bill⟩ := buildRoutine_runs path eq ptr stop
  obtain ⟨t,free,hp⟩ := releaseColumnTreeRoutine_runs (s:=u) tree part.eq part.sep
  have run := (Routine.seq_runs (port 27) build free).mono le_rfl (max_le le_rfl build.output_size)
  refine ⟨_,_,run,Hardware.audited run,hp,?_⟩
  rw [length,Nat.add_mul,Nat.add_mul,Nat.one_mul];omega

end Ranked
end DCH.Unified.Merger.TwoPhaseEngine
