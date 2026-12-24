module

public import DCH.Merger.Machine.ScanPivotDynamicPipeline
import Mathlib.Tactic

/-! The staged source splice exposes its predecessor in register seven and its successor in register eight. Collect the intervening allocated addresses by following forward links. Both the traversal and one packet allocation per item are counted. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Dynamic BridgeCode.Capture

inductive Gather (heap : Storage) (stop : ℕ) : ℕ → List Ptr → ℕ → Prop
  | done {u} (hit : FingerTree.Code.read heap u 1=some (.ptr stop)) : Gather heap stop u [] 1
  | more {u v rest k} (next : FingerTree.Code.read heap u 1=some (.ptr v)) (ne : v≠stop)
      (tail : Gather heap stop v rest k) : Gather heap stop u (.cell v::rest) (k+2)

def Packet (m : Mem) (xs : List Ptr) (cost : ℕ) :=
  ∃u v,m.reg 7=.ptr u ∧ m.reg 8=.ptr v ∧ Gather m.heap v u xs cost

theorem gather {heap : Storage} {u v : ℕ} {xs : List ℕ}
    (ok : Links heap 1 (u::xs) (.ptr v)) (ne : v∉xs) :
    Gather heap v u (xs.map Ptr.cell) (2*xs.length+1) := by
  induction xs generalizing u with
  | nil => exact .done ok.1
  | cons x xs ih =>
    obtain ⟨neq,other⟩ := not_or.mp (mt List.mem_cons.mpr ne)
    rw [List.map_cons,List.length_cons,show 2*(xs.length+1)+1=2*xs.length+1+2 by omega]
    exact .more ok.1 (Ne.symm neq) (ih ok.2 other)

theorem gather_packet {root : ℕ} {a b : Cell} {pre tail fresh : List Cell} {m : Mem}
    (live : Thread m.heap root (pre++(a::fresh)++b::tail))
    (left : m.reg 7=.ptr a.addr) (right : m.reg 8=.ptr b.addr) :
    Packet m ((fresh.map Cell.addr).map Ptr.cell) (2*fresh.length+1) := by
  have links := live.forward.2
  have uniq := (List.nodup_cons.mp live.unique).2
  simp only [List.map_append,List.map_cons,links_append,List.nodup_append] at links uniq
  have no : b.addr∉fresh.map Cell.addr :=
    fun found => uniq.2.2 _ (List.mem_append_right _ (List.mem_cons_of_mem a.addr found)) _ List.mem_cons_self rfl
  refine ⟨_,_,left,right,?_⟩
  simpa only [List.length_map] using gather (u:=a.addr) links.1.2 no

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
