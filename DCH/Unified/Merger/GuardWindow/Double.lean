module

public import DCH.Unified.Merger.GuardWindow.Renew
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Direction
open PhysMergerWindow
abbrev State := Store (Width+16) 10
def both := Banks.join routine routine (Banks.right Width 16 8)

variable {a b : Plan} {rest h : Rows 10}

theorem Done.frame {t : State} (done : Done a rest t) :
    ∃ extra, t.heap = extra ∪ rest ∧ extra.Disjoint rest := by
  obtain ⟨_,guards,cuts,g,_,out,_,_,heap,dis,_⟩ := done.result
  exact ⟨g ∪ (guards ∪ cuts),heap.trans (rows_union_assoc ..).symm,
    rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp dis).2,
      (rows_disjoint_union_right.mp out.sep).2⟩⟩

structure PairReady (a b : Plan) (h rest : Rows 10) (pool : Finset Point) : Prop where
  views : ∃ f k, Ready a h pool f (b.spent ∪ k) ∧
    Ready b (b.spent ∪ k) pool k rest ∧
    ∀ (t : State) extra, Done a (b.spent ∪ k) t → t.heap = extra ∪ (b.spent ∪ k) →
      extra.Disjoint (b.spent ∪ k) →
      Relink.Aligned (b.chain ∪ (rest ∪ extra)) b.addr b.model.length b.w.result.2

structure Paired (a b : Plan) (rest : Rows 10) (t : Store ((Width+16)+(Width+16)) 10) : Prop where
  result : ∃ (u v : State) (k extra : Rows 10), Done a (b.spent ∪ k) u ∧ Done b (rest ∪ extra) v ∧
    u.heap = extra ∪ (b.spent ∪ k) ∧ extra.Disjoint (b.spent ∪ k) ∧ extra.Disjoint rest ∧
    t = Banks.store u.reg v.reg v.heap
  frame : ∃ extra, t.heap = extra ∪ rest ∧ extra.Disjoint rest

def ports (a b : Plan) := (Banks.store a.ports b.ports ∅).reg

set_option maxHeartbeats 600000 in
theorem pair_runs {pool : Finset Point} (r : PairReady a b h rest pool) :
    ∃ t, both.Runs ⟨ports a b,h⟩ t (a.cost+1+b.cost)
      (h.keys.card+4*(a.w.size+b.w.size)) ∧ Paired a b rest t := by
  obtain ⟨⟨f,k,first,second,aligned⟩⟩ := r
  obtain ⟨u,go,left⟩ := runs a first
  obtain ⟨extra,eq,sep⟩ := left.frame
  obtain ⟨ds,dk⟩ := rows_disjoint_union_right.mp sep
  have ext : Tape.Fenced b.v b.m b.b b.d (extra ∪ k) b.w (b.chain ∪ (rest ∪ extra)) := by
    have x := Tape.transfer (h:=∅) (k:=extra) second.localTapes (by simpa using dk)
      (fun _ m => (Finmap.notMem_empty m).elim)
    simpa only [Finmap.union_empty,Finmap.empty_union,rows_union_assoc] using x
  obtain ⟨gs,_,e,_⟩ := second.localTapes.guards
  have dx := rows_disjoint_comm dk
  rw [e,rows_disjoint_union_left,rows_disjoint_union_left] at dx
  have ready : Ready b u.heap pool (extra ∪ k) (rest ∪ extra) := by
    refine ⟨?_,rows_disjoint_union_right.mpr ⟨rows_disjoint_comm ds,second.sep⟩,
      ext,rows_disjoint_union_right.mpr ⟨second.apart,dx.2.1⟩,
      second.inside,aligned u extra left eq sep⟩
    rw [eq,← rows_union_assoc,rows_union_comm ds,rows_union_assoc]
  obtain ⟨v,run,right⟩ := runs b ready
  obtain ⟨other,final,dis⟩ := right.frame
  have le : u.heap.keys.card ≤ h.keys.card+4*a.w.size := go.output_size
  have tr := Banks.runs (Banks.right Width 16 8) go run
  refine ⟨_,tr.mono le_rfl (by omega),⟨u,v,k,extra,left,right,eq,sep,rows_disjoint_comm dx.2.2,rfl⟩,
    other ∪ extra,?_,rows_disjoint_union_left.mpr
      ⟨(rows_disjoint_union_right.mp dis).1,rows_disjoint_comm dx.2.2⟩⟩
  change v.heap = _
  rw [final,rows_union_comm dx.2.2,rows_union_assoc]

end Direction

end DCH.Unified.Merger.GuardWindow
