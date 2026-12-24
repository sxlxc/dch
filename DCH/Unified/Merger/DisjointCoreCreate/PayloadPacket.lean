module
public import DCH.Unified.Merger.DisjointCoreCreate.PayloadPush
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

open FingerTree24Mut (Item)
open Splitter (Packet firstPtr values)
namespace Payload

def collect := repeatWhileNeq 0 1 8 emit
def packet : TieBookWrapper.Code := .seq 8 ((Step.clear 10).toRoutine 8) collect
variable {s : Mem} {f : Heap} {vs : List Loc} {w stop : Word} {r : ℝ} {xs : List Item}

theorem collect_runs (a : Path f stop w vs) (p : Packet f xs s.heap) (ptr : s.reg 0 = w)
    (halt : s.reg 1 = stop) (rad : s.reg 2 = .scalar r) (head : s.reg 10 = firstPtr xs) :
    ∃ t ys, collect.Runs s t (78*vs.length+1) (s.size+vs.length) ∧
      Packet f ys t.heap ∧ t.reg 10 = firstPtr ys ∧
      values ys = vs.map (entry r) ++ values xs := by
  induction a generalizing xs s with
  | nil =>
    have done_ : collect.Runs s s 1 s.size := whileNeq_done (ptr.trans halt.symm)
    exact ⟨s,xs,done_,p,head,rfl⟩
  | @snoc w vs v _ src live ih =>
    obtain ⟨u,i,one,q,hd,e,h,k,b⟩ := emit_runs p head src ptr rad
    obtain ⟨t,ys,two,out,cur,eq⟩ := ih q h (k.trans halt) b hd
    have ne : s.reg 0 ≠ s.reg 1 := by rw [ptr,halt];exact live
    have sz := one.output_size
    refine ⟨_,_,(whileNeq_step ne one two).mono (by simp;omega) (by simp;omega),out,cur,?_⟩
    rw [eq,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
    exact congrArg (vs.map (entry r) ++ ·) (congrArg (· :: values xs) e)

theorem packet_runs (a : Path s.heap (s.reg 1) (s.reg 0) vs) (b : s.reg 2 = .scalar r) :
    ∃ t ys, packet.Runs s t (78*vs.length+3) (s.size+vs.length) ∧
      Packet s.heap ys t.heap ∧ t.reg 10 = firstPtr ys ∧
      values ys = vs.map (entry r) ∧ ys.length = vs.length := by
  let u := s.put 10 .nil
  have one : ((Step.clear 10).toRoutine 8).Runs s u 1 s.size := (Step.sound _ _ rfl).1
  obtain ⟨t,ys,two,p,ptr,eq⟩ := collect_runs (s:=u) a .nil rfl rfl b rfl
  rw [show values [] = [] from rfl,List.append_nil] at eq
  have size : u.size = s.size := rfl
  exact ⟨_,_,(Routine.seq_runs 8 one two).mono (by omega) (by omega),p,ptr,eq,
    by simpa [values] using congrArg List.length eq⟩

theorem ordered (eq : values xs = vs.map (entry r))
    (ord : (vs.map (key r)).Pairwise (· < ·)) : (xs.map Item.key).Pairwise (· < ·) := by
  have e := congrArg (List.map Prod.fst) eq
  rw [values,List.map_map,List.map_map] at e
  change xs.map Item.key = vs.map (key r) at e
  rw [e];exact ord

end Payload
end DCH.Unified.Merger.DisjointCoreCreate
