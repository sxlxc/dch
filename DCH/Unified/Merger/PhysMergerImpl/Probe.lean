module

public import DCH.Unified.Merger.PhysMergerImpl.Phase
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Phase
open SymbolicApply SplitterIO MergerCharges
open Splitter (physSplitter values firstPtr)
open FingerTree24Mut (Item)
open FingerTree24SplitJoin (Rep)
open Color (port)

variable {s : Color.State} {base frame : Rows 10} {side : Bool}
    {ps : List Point} {red blue : SymShortcut}

theorem paused_runs {xs p h} {old next : ProtectedColoring (values xs).length}
      (mode : s.reg (port 2) = s.reg (port 3))
      (tree : physSplitter.closed (s.reg (port 0)) (values xs) old p h)
      (heap : s.heap = h ∪ frame) (sep : h.Disjoint frame) (shrink : old.Shrinks next)
      (r : Probe.Line frame (s.reg (port 4)) red) (b : Probe.Line frame (s.reg (port 5)) blue)
    (data : Seed.Payloads base side ps xs) (inc : Seed.Contains base frame)
    (colors : Probe.Colors side ps red blue next) :
    ∃ t z k, probe.Runs s t k (frame.keys.card+physSplitter.C*(1+ps.length)) ∧
      Probe.Partition (values xs) next (t.base (R:=32) (K:=MarkRegs)) frame z ∧
      TreeBill p z k (((1+oracleCost)*(physSplitter.C+Probe.trimCost+15)+1)+2) := by
    obtain ⟨t,z,k,run,out,bill⟩ := Probe.queryPartition_runs tree data inc heap sep shrink r b colors
    have price : TreeBill _ _ _ ((1+oracleCost)*(physSplitter.C+Probe.trimCost+15)+1) := TreeBill.partition bill
    refine ⟨t,z,k+1,dispatch1 mode run,out,?_⟩
    exact add_fee price (Nat.le_succ _)

theorem opened_runs {xs p h} {c : ProtectedColoring (values xs).length}
      (mode : s.reg (port 2) ≠ s.reg (port 3)) (one : s.reg (port 2) = s.reg (port 6))
      (tree : Splitter.OpenTreeRep (s.base (R:=32) (K:=MarkRegs)) xs p h frame)
      (r : Probe.Line frame (s.reg (Probe.input 0)) red)
      (b : Probe.Line frame (s.reg (Probe.input 1)) blue)
    (data : Seed.Payloads base side ps xs) (inc : Seed.Contains base frame)
    (colors : Probe.Colors side ps red blue c) :
    ∃ t z k, probe.Runs s t k (frame.keys.card+physSplitter.C*(1+ps.length)) ∧
      Probe.Partition (values xs) c (t.base (R:=32) (K:=MarkRegs)) frame z ∧
      TreeBill (physSplitter.scale*p) z k ((openFee ps.length)+2) := by
    obtain ⟨_,_,_,go,res,price⟩ := Probe.closeQuery_runs tree data inc r b colors
    obtain ⟨t,z,k,run,out,bill⟩ := normalize go res price
    refine ⟨t,z,k+1+1,dispatch2 mode one run,out,?_⟩
    exact add_fee bill le_rfl

theorem joined_runs {xs mid ys p q a b g} {c : ProtectedColoring (values (xs ++ mid ++ ys)).length}
      (mode : s.reg (port 2) ≠ s.reg (port 3)) (two : s.reg (port 2) ≠ s.reg (port 6))
      (left : Rep (s.reg (port 0)) (s.reg (port 24)) (s.reg (port 25)) (values xs) p a)
      (right : Rep (s.reg (port 7)) (s.reg (port 8)) (s.reg (port 9)) (values ys) q b)
      (nx : s.reg (port 26) = .scalar xs.length) (ny : s.reg (port 10) = .scalar ys.length)
      (packet : Splitter.Packet frame mid g) (ptr : s.reg (port 31) = firstPtr mid)
      (heap : s.heap = a ∪ b ∪ g) (dis : a.Disjoint b) (sep : (a ∪ b).Disjoint g)
      (sorted : ((values xs ++ values mid ++ values ys).map Prod.fst).Pairwise (· < ·))
      (r : Probe.Line frame (s.reg (Probe.input 0)) red)
      (l : Probe.Line frame (s.reg (Probe.input 1)) blue)
      (lo : c.redEnd.val ≤ xs.length + mid.length) (hi : xs.length ≤ c.beforeBlue.val)
    (data : Seed.Payloads base side ps (xs ++ mid ++ ys)) (inc : Seed.Contains base frame)
    (colors : Probe.Colors side ps red blue c) :
    ∃ t z k, probe.Runs s t k (frame.keys.card+physSplitter.C*(1+ps.length)) ∧
      Probe.Partition (values (xs ++ mid ++ ys)) c (t.base (R:=32) (K:=MarkRegs)) frame z ∧
      TreeBill (physSplitter.scale*(p+q)) z k ((openFee mid.length)+2) := by
    obtain ⟨_,_,_,go,res,price⟩ := Probe.joinQuery_runs left right nx ny packet ptr heap dis sep
      sorted data inc r l colors lo hi
    obtain ⟨t,z,k,run,out,bill⟩ := normalize go res price
    refine ⟨t,z,k+1+1,dispatch3 mode two run,out,?_⟩
    exact add_fee bill le_rfl


theorem probe_runs {s : Color.State} {base frame : Rows 10} {side : Bool}
    {ps : List Point} {red blue : SymShortcut} {xs : List Item}
    {c : ProtectedColoring (values xs).length} {p fee : ℕ}
    (state : Input s base frame side ps red blue xs c p fee)
    (data : Seed.Payloads base side ps xs) (inc : Seed.Contains base frame)
    (colors : Probe.Colors side ps red blue c) :
    ∃ t z k, probe.Runs s t k (frame.keys.card+physSplitter.C*(1+ps.length)) ∧
      Probe.Partition (values xs) c (t.base (R:=32) (K:=MarkRegs)) frame z ∧
      TreeBill p z k (fee+2) := by
  induction state with
  | paused mode tree heap sep shrink r b =>
    exact paused_runs mode tree heap sep shrink r b data inc colors
  | opened mode one tree r b =>
    exact opened_runs mode one tree r b data inc colors
  | joined mode two left right nx ny packet ptr heap dis sep sorted r b lo hi =>
    exact joined_runs mode two left right nx ny packet ptr heap dis sep sorted r b lo hi data inc colors

end Phase

end DCH.Unified.Merger.PhysMergerImpl
