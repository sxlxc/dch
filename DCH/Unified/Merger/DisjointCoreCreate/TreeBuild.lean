module
public import DCH.Unified.Merger.DisjointCoreCreate.TreeClose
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
open SplitterFast (fastSplitter)
open Splitter (Packet firstPtr values)
open TieBookWrapper (Split)
namespace Payload

structure Built (vs : List Loc) (r : ℝ) (w : Word) (p : ℕ) (h : Heap) : Prop where
  stored : Sealed w (vs.map (entry r)) p h
  reserve : rate_sp*p + I_walk*vs.length ≤ treeRate*(1+vs.length)
  size : h.keys.card ≤ 2*vs.length+2

variable {s : State} {vs : List Loc} {r : ℝ} {f : Heap} {xs : List Item}

theorem tree_runs (pkt : Packet f xs s.heap) (head : s.reg 31 = firstPtr xs)
    (ord : (xs.map Item.key).Pairwise (· < ·)) :
    ∃ t q h w, buildTree.Runs s t w (f.keys.card+2*xs.length+2) ∧
      Split t.heap h f ∧ Sealed (t.reg 0) (values xs) q h ∧
      w + (rate_sp*q + I_walk*xs.length) ≤ treeRate*(1+xs.length) := by
  obtain ⟨u,p,a,k,one,hu,sep,openTree,paid⟩ := fastSplitter.ofList_fast_runs pkt head ord
  obtain ⟨t,q,h,two,sp,rep,drop⟩ := close_runs openTree hu sep
  have sz := one.output_size
  have cap := paid.trans (Nat.mul_le_mul_right _ fastSplitter.build_le)
  change q ≤ fastSplitter.openPhi (values xs) p at drop
  refine ⟨t,q,h,_,(Routine.seq_runs 27 one two).mono le_rfl (by omega),sp,rep,?_⟩
  exact build_fee cap drop rfl

theorem sealed_runs (a : Path s.heap (s.reg 1) (s.reg 0) vs) (b : s.reg 2 = .scalar r)
    (ord : (vs.map (key r)).Pairwise (· < ·)) :
    ∃ t q h, build.Runs s t ((treeRate+78)*(1+vs.length)) (s.size+2*vs.length+2) ∧
      Split t.heap h s.heap ∧ Built vs r (t.reg 0) q h := by
  obtain ⟨u,ys,go,p,hd,e,l⟩ := load_runs a b
  obtain ⟨t,q,h,w,run,hp,cl,paid⟩ := tree_runs p hd (ordered e ord)
  rw [l] at run paid
  rw [e] at cl
  change buildTree.Runs u t w (s.size+2*vs.length+2) at run
  have sz := run.output_size
  rw [Store.size,hp.size,Store.size] at sz
  exact ⟨_,_,_,(Routine.seq_runs 27 go run).mono (by rw [Nat.add_mul];omega)
    (by omega),hp,cl,by omega,by omega⟩

theorem entries (r : ℝ) (vs : List Loc) :
    (vs.map (key r)).zip (vs.map fun v => Word.ptr v.cache) = vs.map (entry r) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [entry,← ih]

theorem keyOrder (r : ℝ) (vs : List Loc) :
    (vs.map (key r)).Forall₂ (fun k v => v.virtual = false → k = v.point.pt.1) vs := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih => exact .cons (raw v r) ih

end Payload
end DCH.Unified.Merger.DisjointCoreCreate
