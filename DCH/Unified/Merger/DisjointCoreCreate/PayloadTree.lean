module
public import DCH.Unified.Merger.DisjointCoreCreate.PayloadPacket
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
open SplitterFast (fastSplitter)
open CertRefine.SplitterIO (allBoth)
namespace Payload

abbrev State := Store 32 10
abbrev Code := Routine 32 10
def load : Code := .seq 27 (packet.bank 16) (rCopy 10 31)
def build : Code := .seq 27 load buildTree
def erase : Code := .seq 27 build fastSplitter.reclaim

variable {s : State} {vs : List Loc} {r : ℝ}

theorem load_runs (a : Path s.heap (s.reg 1) (s.reg 0) vs) (b : s.reg 2 = .scalar r) :
    ∃ t ys, load.Runs s t (78*vs.length+5) (s.size+vs.length) ∧
      Packet s.heap ys t.heap ∧ t.reg 31 = firstPtr ys ∧
      values ys = vs.map (entry r) ∧ ys.length = vs.length := by
  obtain ⟨t,ys,go,p,hd,e,l⟩ := packet_runs (s:=s.base (K:=16)) a b
  let rest := s.extra (R:=16) (K:=16)
  have call := packet.bank_runs rest go
  rw [show (s.base (K:=16)).extend rest = s from Store.extend_base (R:=16) (K:=16) s] at call
  have sz : (t.extend rest).size ≤ s.size+vs.length := call.output_size
  have ptr : (t.extend rest).reg 10 = firstPtr ys := hd
  refine ⟨_,_,(Routine.seq_runs 27 call (rCopy_runs (t.extend rest) 10 31)).mono
    (by omega) (max_le le_rfl sz),p,?_,e,l⟩
  simp [Store.put,ptr]

theorem build_runs (a : Path s.heap (s.reg 1) (s.reg 0) vs) (b : s.reg 2 = .scalar r)
    (ord : (vs.map (key r)).Pairwise (· < ·)) :
    ∃ t q h w, build.Runs s t w (s.size+2*vs.length+2) ∧
      TieBookWrapper.Split t.heap h s.heap ∧
      fastSplitter.closed (t.reg 0) (vs.map (entry r)) (allBoth _) q h ∧
      w + (rate_sp*q + I_walk*vs.length) ≤ (treeRate+78)*(1+vs.length) ∧
      rate_sp*q + I_walk*vs.length ≤ treeRate*(1+vs.length) := by
  obtain ⟨u,ys,go,p,hd,e,l⟩ := load_runs a b
  obtain ⟨t,q,h,w,run,hp,sep,cl,paid⟩ := buildTree_runs p hd (ordered e ord)
  rw [l] at run paid
  rw [e] at cl
  change buildTree.Runs u t w (s.size+2*vs.length+2) at run
  exact ⟨_,_,_,_,(Routine.seq_runs 27 go run).mono le_rfl (by omega),⟨hp,sep⟩,cl,
    by rw [Nat.add_mul];omega,by omega⟩

theorem erase_runs (a : Path s.heap (s.reg 1) (s.reg 0) vs) (b : s.reg 2 = .scalar r)
    (ord : (vs.map (key r)).Pairwise (· < ·)) :
    ∃ t, erase.Runs s t ((treeRate+78)*(1+vs.length)+1+fastSplitter.C*(1+(2*vs.length+2)))
      (s.size+2*vs.length+2) ∧ t.heap = s.heap := by
  obtain ⟨u,q,h,w,go,split,rep,paid,_⟩ := build_runs a b ord
  obtain ⟨t,run,out⟩ := fastSplitter.reclaim_runs u rep split.eq split.sep
  have sz := go.output_size
  have room : h.keys.card ≤ 2*vs.length+2 := by
    rw [Store.size,split.size,Store.size] at sz;omega
  have fee := Nat.mul_le_mul_left fastSplitter.C (Nat.add_le_add_left room 1)
  exact ⟨_,(Routine.seq_runs 27 go run).mono (by omega) (max_le le_rfl sz),out⟩

end Payload
end DCH.Unified.Merger.DisjointCoreCreate
