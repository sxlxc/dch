module

public import DCH.Unified.Merger.GuardWindowBridge.Dispatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Wire
open PhysMergerWindow SymbolicCreate PointerBridgeSearch

structure Config where
  r : Fin CreateRegs → Word
  spent : Rows 10
  chain : Rows 10
  addr : ℕ → ℕ
  model : SymbolicBridgeSearch.SymSearchChain
  j : Links
  stored : PtrChainStored chain addr model j
  paired : Link.Reciprocal model.length j
  retire : Tape.Spent r spent

def plan (x : Views.Input) (c : Config) : Direction.Plan :=
  ⟨x.vertices.port,x.markers.port,x.band,c.r,Views.ports .nil,x.window,c.spent,c.chain,
    c.addr,c.model,c.j,c.stored,c.paired,c.retire⟩

def load (x : Views.Input) (c : Config) (w : Word) := Ports.withHead (plan x c) w

structure Partition (x : Views.Input) (c : Config) (pool : Finset Point)
    (h g rest : Rows 10) : Prop where
  split : ∃ extra, c.chain ∪ rest = x.base ∪ extra ∧ extra.Disjoint (g ∪ x.base) ∧
    h = c.spent ∪ ((g ∪ x.base) ∪ extra) ∧ c.spent.Disjoint ((g ∪ x.base) ∪ extra)
  apart : c.chain.Disjoint rest
  inside : x.window.InPool pool
  indexed : Relink.Aligned (c.chain ∪ rest) c.addr c.model.length x.window.result.2

theorem ready {x : Views.Input} {c : Config} {pool : Finset Point} {h g rest : Rows 10} {w : Word}
    (a : Views.Built x g w) (p : Partition x c pool h g rest) :
    ∃ f, Direction.Ready (load x c w) h pool f rest := by
  obtain ⟨extra,eq,dis,m,sep⟩ := p.split
  have ex := Tape.transfer (k:=∅) a.ready (fun _ k => (Finmap.notMem_empty k).elim) dis
  rw [Finmap.empty_union,Finmap.union_empty,← eq] at ex
  refine ⟨_,m,sep,?_,p.apart,p.inside,p.indexed⟩
  change Tape.Fenced _ _ _ (Function.update (Views.ports .nil) cInGuards w) _ _ _
  rw [Views.ports,Function.update_idem]
  exact ex

abbrev W := Direction.Width+16
abbrev Width := (Dispatch.Width+W)+W
def src := Banks.right Front.Width ServedWidth (Fin.castAdd Queue.R Dispatch.first)
def dst := Fin.castAdd W (Banks.right Front.Width ServedWidth (Fin.castAdd Queue.R Dispatch.second))
def program := Banks.feed (Banks.feed Dispatch.program Direction.routine src Ports.input)
  Direction.routine dst Ports.input

def args (r : Fin Dispatch.Width → Word) (a b : Direction.Plan) :=
  (Banks.store (Banks.store r a.ports ∅).reg b.ports ∅).reg

def cost (n : ℕ) (rs : List SearchResult) (a b : Direction.Plan) :=
  Dispatch.cost n rs + 3 + a.cost + 3 + b.cost

theorem execute {u t : Store Dispatch.Width 10} {n peak : ℕ} {rs : List SearchResult}
    {a b : Direction.Plan} {f rest pool} {post : Direction.State → Prop}
    (go : Dispatch.program.Runs u t (Dispatch.cost n rs) peak)
    (one : Direction.Ready (Ports.withHead a (t.reg src)) t.heap pool f rest)
    (two : ∀ v, Direction.Done (Ports.withHead a (t.reg src)) rest v →
      ∃ g k, Direction.Ready (Ports.withHead b (t.reg (Banks.right Front.Width ServedWidth
        (Fin.castAdd Queue.R Dispatch.second)))) v.heap pool g k ∧
      ∀ w, Direction.Done (Ports.withHead b (t.reg (Banks.right Front.Width ServedWidth
        (Fin.castAdd Queue.R Dispatch.second)))) k w → post w) :
    ∃ (v w : Direction.State) (k : Rows 10), program.Runs ⟨args u.reg a b,u.heap⟩
      (Banks.store (Banks.store t.reg v.reg v.heap).reg w.reg w.heap)
      (cost n rs a b) (peak+4*(a.w.size+b.w.size)) ∧
      Direction.Done (Ports.withHead a (t.reg src)) rest v ∧
      Direction.Done (Ports.withHead b (t.reg (Banks.right Front.Width ServedWidth
        (Fin.castAdd Queue.R Dispatch.second)))) k w ∧ post w := by
  obtain ⟨v,x,d⟩ := Direction.runs _ one
  obtain ⟨g,k,more,done⟩ := two v d
  obtain ⟨w,y,e⟩ := Direction.runs _ more
  have le : t.heap.keys.card ≤ peak := go.output_size
  have size : v.heap.keys.card ≤ t.heap.keys.card+4*a.w.size := x.output_size
  have first := Banks.feed_runs (b:=a.ports) src Ports.input go
    (show Direction.routine.Runs _ v a.cost (t.heap.keys.card+4*a.w.size) from
      by unfold Store.put;rw [Ports.load];exact x)
  have last := Banks.feed_runs (b:=b.ports) dst Ports.input first
    (show Direction.routine.Runs _ w b.cost (v.heap.keys.card+4*b.w.size) from
      by unfold Store.put dst;rw [Ports.load,Banks.left_reg];exact y)
  refine ⟨v,w,k,last.mono (by unfold cost;omega) ?_,d,e,done _ e⟩
  change max (max peak (max t.heap.keys.card _)) (max v.heap.keys.card _) ≤ _
  omega

end Wire

end DCH.Unified.Merger.GuardWindowBridge
