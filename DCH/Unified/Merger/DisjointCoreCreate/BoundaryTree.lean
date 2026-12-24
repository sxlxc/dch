module
public import DCH.Unified.Merger.DisjointCoreCreate.BoundaryPair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

namespace Archive
open TieBookWrapper (Split rightRead)
open SymbolicCreate (HeapSub)

def treeArgs : Step 35 10 := .seqList [.copy 0 33,.copy 19 0,.copy 20 1,.copy 21 2]
def plant : Routine 35 10 := .seq 9 (treeArgs.toRoutine 9) (Payload.build.bank 3)
def build (l r : Kind) : Routine 35 10 := .seq 9 (boundsCode l r) plant

variable {s : Wide} {a b : EndSpec} {r : ℝ} {vs : List Loc} {f g h : Heap}

theorem plant_runs (path : Payload.Path s.heap (s.reg 20) (s.reg 19) vs)
    (rad : s.reg 21 = .scalar r) (ord : (vs.map (Payload.key r)).Pairwise (· < ·)) :
    ∃ t q k, plant.Runs s t ((treeRate+78)*(1+vs.length)+8) (s.size+2*vs.length+2) ∧
      Split t.heap k s.heap ∧ Payload.Built vs r (t.reg 0) q k ∧
      t.reg 32 = s.reg 32 ∧ t.reg 33 = s.reg 0 ∧ t.reg 34 = s.reg 34 := by
  let y := (((s.put 33 (s.reg 0)).put 0 (s.reg 19)).put 1 (s.reg 20)).put 2 (s.reg 21)
  have go : (treeArgs.toRoutine 9).Runs s y 7 s.size := (Step.sound _ _ rfl).1
  obtain ⟨u,q,k,run,part,built⟩ := Payload.sealed_runs (s:=y.base (K:=3)) path rad ord
  have call := Payload.build.bank_runs (y.extra (R:=32) (K:=3)) run
  rw [Store.extend_base] at call
  have keep (i : Fin 3) : (u.extend (y.extra (R:=32) (K:=3))).reg (Fin.natAdd 32 i) =
      y.reg (Fin.natAdd 32 i) := by simp [Store.extend,Store.extra]
  refine ⟨_,_,_,(Routine.seq_runs 9 go call).mono (by omega) ?_,part,built,keep 0,keep 1,keep 2⟩
  exact max_le (by omega) le_rfl

structure Layers (f total : Heap) (a b : EndSpec) (lo hi : BoundRec) (vs : List Loc) (r : ℝ)
    (w : Word) (q : ℕ) (k : Heap) : Prop where
  split : ∃ g h, Split total k (h ∪ (g ∪ f)) ∧ h.Disjoint (g ∪ f) ∧ g.Disjoint f ∧
    Bound a lo g ∧ Bound b hi h
  tree : Payload.Built vs r w q k

theorem build_runs (params : Parameters s a b) (path : Payload.Path s.heap (s.reg 20) (s.reg 19) vs)
    (rad : s.reg 21 = .scalar r) (ord : (vs.map (Payload.key r)).Pairwise (· < ·)) :
    ∃ t lo hi q k, (build a.kind b.kind).Runs s t
      ((treeRate+78)*(1+vs.length)+80) (s.size+2*vs.length+6) ∧
      Layers s.heap t.heap a b lo hi vs r (t.reg 0) q k ∧
      t.reg 32 = .ptr lo.addr ∧ t.reg 33 = .ptr hi.addr ∧ t.reg 34 = s.reg 34 := by
  obtain ⟨u,lo,hi,g,h,go,hp,sep,l,z,L,H,x,y,d,top⟩ := pair_runs params
  have sub : HeapSub s.heap u.heap := by
    rw [hp.eq];exact fun _ _ e => rightRead hp.sep (rightRead sep e)
  obtain ⟨t,q,k,run,split,tree,i,j,c⟩ := plant_runs (s:=u) (by rw [x,y];exact path.mono sub)
    (d.trans rad) ord
  rw [hp.eq] at split
  have sz := go.output_size
  exact ⟨t,lo,hi,q,k,(Routine.seq_runs 9 go run).mono (by omega) (by omega),
    ⟨⟨g,h,split,hp.sep,sep,l,z⟩,tree⟩,i.trans L,j.trans H,c.trans top⟩

end Archive
end DCH.Unified.Merger.DisjointCoreCreate
