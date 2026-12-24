module

public import DCH.Unified.Merger.MergerCharges.Trees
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


/-- Slots 2, 3 and 6 select the operation before the splitter takes
control. Normalizing a hit removes its duplicate pivot. -/
def probe : Routine Color.R 10 :=
  ifEq (port 2) (port 3) Probe.queryPartition
    (ifEq (port 2) (port 6) (Probe.normalize Probe.closeQuery)
      (Probe.normalize Probe.joinQuery))

def openFee (n : ℕ) := (1+oracleCost)*(physSplitter.C*(1+n)+physSplitter.C)+5 +
  ((1+oracleCost)*(Probe.trimCost+15)+1)

/-- Resident splitter ports for the three different entry configurations.
The charge argument excludes the two dispatch comparisons. -/
inductive Input (s : Color.State) (base frame : Rows 10) (side : Bool)
    (ps : List Point) (red blue : SymShortcut) :
    (xs : List Item) → ProtectedColoring (values xs).length → ℕ → ℕ → Prop where
  | paused {xs p h} {old next : ProtectedColoring (values xs).length}
      (mode : s.reg (port 2) = s.reg (port 3))
      (tree : physSplitter.closed (s.reg (port 0)) (values xs) old p h)
      (heap : s.heap = h ∪ frame) (sep : h.Disjoint frame) (shrink : old.Shrinks next)
      (r : Probe.Line frame (s.reg (port 4)) red) (b : Probe.Line frame (s.reg (port 5)) blue) :
      Input s base frame side ps red blue xs next p ((1+oracleCost)*(physSplitter.C+Probe.trimCost+15)+1)
  | opened {xs p h} {c : ProtectedColoring (values xs).length}
      (mode : s.reg (port 2) ≠ s.reg (port 3)) (one : s.reg (port 2) = s.reg (port 6))
      (tree : Splitter.OpenTreeRep (s.base (R:=32) (K:=MarkRegs)) xs p h frame)
      (r : Probe.Line frame (s.reg (Probe.input 0)) red)
      (b : Probe.Line frame (s.reg (Probe.input 1)) blue) :
      Input s base frame side ps red blue xs c (physSplitter.scale*p) (openFee ps.length)
  | joined {xs mid ys p q a b g} {c : ProtectedColoring (values (xs ++ mid ++ ys)).length}
      (mode : s.reg (port 2) ≠ s.reg (port 3)) (two : s.reg (port 2) ≠ s.reg (port 6))
      (left : Rep (s.reg (port 0)) (s.reg (port 24)) (s.reg (port 25)) (values xs) p a)
      (right : Rep (s.reg (port 7)) (s.reg (port 8)) (s.reg (port 9)) (values ys) q b)
      (nx : s.reg (port 26) = .scalar xs.length) (ny : s.reg (port 10) = .scalar ys.length)
      (packet : Splitter.Packet frame mid g) (ptr : s.reg (port 31) = firstPtr mid)
      (heap : s.heap = a ∪ b ∪ g) (dis : a.Disjoint b) (sep : (a ∪ b).Disjoint g)
      (sorted : ((values xs ++ values mid ++ values ys).map Prod.fst).Pairwise (· < ·))
      (r : Probe.Line frame (s.reg (Probe.input 0)) red)
      (l : Probe.Line frame (s.reg (Probe.input 1)) blue)
      (lo : c.redEnd.val ≤ xs.length + mid.length) (hi : xs.length ≤ c.beforeBlue.val) :
      Input s base frame side ps red blue (xs ++ mid ++ ys) c
        (physSplitter.scale*(p+q)) (openFee mid.length)

theorem normalize {s t : Color.State} {code : Routine Color.R 10} {n k peak z p : ℕ}
    {frame : Rows 10} {es : Entries} {c : ProtectedColoring es.length}
    (run : code.Runs s t k peak) (reply : Reply physSplitter.closed physSplitter.scale es c t frame z)
    (paid : k+(1+oracleCost)*z ≤ (1+oracleCost)*(physSplitter.scale*p+
      physSplitter.C*(1+n)+physSplitter.C)+5) :
    ∃ v y w, (Probe.normalize code).Runs s v w peak ∧
      Probe.Partition es c (v.base (R:=32) (K:=MarkRegs)) frame y ∧
      TreeBill (physSplitter.scale*p) y w (openFee n) := by
  obtain ⟨v,y,w,go,out,fee⟩ := Probe.normalize_runs run reply
  have price := TreeBill.thenQuery paid
  refine ⟨v,y,w,go,out,?_⟩
  unfold TreeBill openFee at *
  omega

theorem add_fee {k w z p f : ℕ} (h : TreeBill p z k f) (le : w ≤ k+2) :
    TreeBill p z w (f+2) := by
  unfold TreeBill at *
  omega

theorem dispatch1 {s t : Color.State} {k z : ℕ}
    (mode : s.reg (port 2) = s.reg (port 3)) (run : Probe.queryPartition.Runs s t k z) :
    probe.Runs s t (k+1) z := by
  unfold probe
  exact (ifEq_true mode run).mono le_rfl (max_le run.input_size le_rfl)

theorem dispatch2 {s t : Color.State} {k z : ℕ}
    (mode : s.reg (port 2) ≠ s.reg (port 3)) (one : s.reg (port 2) = s.reg (port 6))
    (run : (Probe.normalize Probe.closeQuery).Runs s t k z) :
    probe.Runs s t (k+1+1) z := by
  unfold probe
  exact (ifEq_false mode (ifEq_true one run)).mono le_rfl
    (max_le run.input_size (max_le run.input_size le_rfl))

theorem dispatch3 {s t : Color.State} {k z : ℕ}
    (mode : s.reg (port 2) ≠ s.reg (port 3)) (two : s.reg (port 2) ≠ s.reg (port 6))
    (run : (Probe.normalize Probe.joinQuery).Runs s t k z) :
    probe.Runs s t (k+1+1) z := by
  unfold probe
  exact (ifEq_false mode (ifEq_false two run)).mono le_rfl
    (max_le run.input_size (max_le run.input_size le_rfl))


end Phase

end DCH.Unified.Merger.PhysMergerImpl
