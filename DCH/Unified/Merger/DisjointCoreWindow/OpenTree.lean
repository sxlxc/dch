module
public import DCH.Unified.Merger.DisjointCoreWindow.OpenPacket
public import DCH.Unified.Merger.DisjointCoreCreate.PayloadTree
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open DisjointCoreCreate.Payload (Path entry key)

namespace PacketSite

def treeBuild : Routine 32 10 :=
  .seq 27 DisjointCoreCreate.Payload.load fastSplitter.ofList

variable {s : Store 32 10} {vs : List Loc} {r : ℝ}

theorem treeBuild_runs (path : Path s.heap (s.reg 1) (s.reg 0) vs) (radius : s.reg 2 = .scalar r)
    (ord : (vs.map (key r)).Pairwise (· < ·)) :
    ∃ t n g w, treeBuild.Runs s t w (s.size+2*vs.length+1) ∧ Split t.heap g s.heap ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) (vs.map (entry r)) n g ∧
      w + (rate_sp*fastSplitter.openPhi (vs.map (entry r)) n + I_walk*vs.length) ≤
        (treeRate+78)*(1+vs.length) := by
  obtain ⟨u,ys,one,packet,head,eq,len⟩ := DisjointCoreCreate.Payload.load_runs path radius
  obtain ⟨t,n,g,w,two,heap,dis,rep,paid⟩ :=
    fastSplitter.ofList_fast_runs packet head (DisjointCoreCreate.Payload.ordered eq ord)
  have fee := build_fee (paid.trans (Nat.mul_le_mul_right _ fastSplitter.build_le)) le_rfl rfl
  rw [eq,len] at fee
  rw [len] at two
  rw [eq] at rep
  refine ⟨t,n,g,_,(Routine.seq_runs 27 one two).mono le_rfl ?_,⟨heap,dis⟩,rep,?_⟩
  · unfold Store.size;omega
  rw [Nat.add_mul];omega

theorem treeWide {v : InitLane.Wide}
    (path : Path v.heap (v.reg 1) (v.reg 0) vs) (radius : v.reg 2 = .scalar r)
    (ord : (vs.map (key r)).Pairwise (· < ·)) :
    ∃ t n g w, (treeBuild.bank 3).Runs v t w (v.size+2*vs.length+1) ∧ Split t.heap g v.heap ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) (vs.map (entry r)) n g ∧
      w + (rate_sp*fastSplitter.openPhi (vs.map (entry r)) n + I_walk*vs.length) ≤
        (treeRate+78)*(1+vs.length) ∧
      t.reg 32 = v.reg 32 ∧ t.reg 33 = v.reg 33 ∧ t.reg 34 = v.reg 34 := by
  obtain ⟨t,n,g,w,run,part,rep,fee⟩ := treeBuild_runs (s:=v.base (R:=32) (K:=3)) path radius ord
  have call := treeBuild.bank_runs (v.extra (R:=32) (K:=3)) run
  rw [Store.extend_base] at call
  exact ⟨_,n,g,w,call,part,rep,fee,rfl,rfl,rfl⟩

theorem entries (vs : List Loc) (r : ℝ) :
    (vs.map (key r)).zip (vs.map fun v => Word.ptr v.cache) = vs.map (entry r) := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => simp [ih,DisjointCoreCreate.Payload.entry]

theorem input_embed {a h f : Heap} {stop cur : Word} {cs : List ℕ}
    (sp : Split h a f) (input : Ray.Input f stop cur cs) : Ray.Input h stop cur cs := by
  induction input with
  | done => exact .done
  | cons more lk pay _ ih =>
    exact .cons more (by rw [sp.eq,rows_union_comm sp.sep];exact TieBookWrapper.leftRead lk) pay ih

end PacketSite

end DCH.Unified.Merger.DisjointCoreWindow
