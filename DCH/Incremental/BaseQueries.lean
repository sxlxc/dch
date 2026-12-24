module

public import DCH.Incremental.BaseDeletion
public import DCH.Machine.StableFields
import Mathlib.Tactic

/-! Vertical and contact queries use the resident deletion-capable base.
They return the answer in registers three through five and restore the
persistent root. Every input and every field of the heap is preserved. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.ResidentBase
open PointerMachine Merger.Physical.BridgeCode RecordFields NeighborPayload
open Primal.Physical.VerticalFold (SmallReply smallPort)
open IntervalTree (DirectionalAnswer BoundAnswer)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open InputRows (Cell Mem)
open scoped Classical

theorem lookup_stable (cmd : Columns.TreeMachine.Code) : Stable (MutableQueries.lookup cmd) :=
  (script_stable _ _).seq (((script_stable _ _).seq ((script_stable _ _).loop _ _) _).seq (script_stable _ _) _) _

def saveRoot : InputRows.Code := assign (.copy 0 16)
def returnReply : InputRows.Code := ops [.assignment (.copy 0 3),.assignment (.copy 1 4),.assignment (.copy 2 5),.assignment (.copy 16 0)]
def returned (s : Mem) := (((s.put 3 (s.reg 0)).put 4 (s.reg 1)).put 5 (s.reg 2)).put 0 (s.reg 16)
def lookup (cmd : Columns.TreeMachine.Code) : Routine 37 6 := .seq 29 (saveRoot.code 29)
  (.seq 29 ((routine (MutableQueries.lookup cmd) 2).bank 21) (returnReply.code 29))

def Reply (s : Mem) : Option Point→Prop
  | none => s.reg 3=.nil
  | some p => s.reg 3=.scalar 0 ∧ s.reg 4=.scalar p.1 ∧ s.reg 5=.scalar p.2

def queryInput (s : Mem) : Store 16 4 := ⟨fun r => s.reg (Fin.castAdd 21 r),Arena.project s.heap⟩

theorem lookup_runs {s : Mem} {xs c ans} (old : BaseAt s xs c) (cmd : Columns.TreeMachine.Code)
    {t k} (run : (MutableQueries.lookup cmd).Runs (queryInput s) t k (queryInput s).size)
    (unchanged : t.heap=(queryInput s).heap) (reply : SmallReply (K:=13) t ans) :
    ∃ u,(lookup cmd).Runs s u (k+11) s.size ∧ BaseAt u xs c ∧ u.heap=s.heap ∧ Reply u ans := by
  let m := s.put 16 (s.reg 0)
  let e := Arena.metadata s.heap
  let b := (store e t).extend (m.extra (K:=21))
  have ev := (lookup_stable cmd).runs e run
  have lifted := (routine (MutableQueries.lookup cmd) 2).bank_runs (m.extra (K:=21)) ev
  have orig : store e (queryInput s)=m.base (K:=21) := by
    change Store.mk _ (heap e (Arena.project s.heap))=Store.mk _ _
    rw [Arena.heap_project]
    congr 1
    funext i
    exact (Function.update_of_ne (show Fin.castAdd 21 i≠(16 : Fin 37) by intro eq;have := congrArg Fin.val eq;simp at this;omega) ..).symm
  rw [orig,Store.extend_base] at lifted
  have size : (queryInput s).size=s.size := by simp [Store.size,queryInput]
  have bh : b.heap=s.heap := by change heap e t.heap=_;rw [unchanged];exact Arena.heap_project _
  have cap : b.size=s.size := congrArg (fun h => h.keys.card) bh
  have start := (saveRoot.sound 29 (show saveRoot.exec s=some m from rfl)).1
  have finish := (returnReply.sound 29 (show returnReply.exec b=some (returned b) from rfl)).1
  have whole := Routine.seq_runs 29 start (Routine.seq_runs 29 lifted finish)
  have high (i : Fin 37) (ge : 16 ≤ i.val) : b.reg i=m.reg i := bank_high (K:=21) m (store e t) i ge
  have low (i : Fin 16) : b.reg (Fin.castAdd 21 i)=t.reg i := by simp [b,Store.extend,store]
  refine ⟨returned b,whole.mono (by change 1+1+(k+1+8)≤_;omega) (by rw [size];change max s.size (max s.size b.size)≤_;rw [cap];simp),
    ⟨bh ▸ old.list,(high 30 (by decide)).trans old.first,old.chart.move (fun _ _ => congrArg _ bh)
      ((high 16 (by decide)).trans (by simp [m,Store.put])) (high 26 (by decide)) (high 29 (by decide)),old.apart⟩,bh,?_⟩
  cases ans with
  | none => exact (low 0).trans reply
  | some p => exact ⟨(low 0).trans reply.1,(low 1).trans reply.2.1,(low 2).trans reply.2.2⟩

theorem vertical_runs {s : Mem} {xs c} (old : BaseAt s xs c) (q : Ratio)
    (num : s.reg 1=.scalar q.num) (den : s.reg 2=.scalar q.den) :
    ∃ u ans,(lookup timeTest).Runs s u (MutableQueries.rate timeTest*(2*logBudget (InputRows.points xs).card+1)+11) s.size ∧
      BaseAt u xs c ∧ u.heap=s.heap ∧ Reply u ans ∧ DirectionalAnswer (InputRows.points xs) q.value ans := by
  obtain ⟨t,ans,run,same,reply,val⟩ := MutableQueries.vertical_runs (queryInput s)
    (old.chart.index.chain.queries old.chart.geometry) old.chart.root q num den
  obtain ⟨u,full,state,mem,ports⟩ := lookup_runs old _ run same reply
  exact ⟨u,ans,full,state,mem,ports,val⟩

theorem contact_runs {s : Mem} {xs c} (old : BaseAt s xs c) (q : Point)
    (x : s.reg 1=.scalar q.1) (y : s.reg 2=.scalar q.2) :
    ∃ u ans,(lookup (endpointTest true)).Runs s u (MutableQueries.rate (endpointTest true)*(2*logBudget (InputRows.points xs).card+1)+11) s.size ∧
      BaseAt u xs c ∧ u.heap=s.heap ∧ Reply u ans ∧ ((Envelope.activity (InputRows.points xs) q).Nonempty →
        BoundAnswer (InputRows.points xs) q ans) := by
  obtain ⟨t,ans,run,same,reply,val⟩ := MutableQueries.contact_runs (queryInput s)
    (old.chart.index.chain.queries old.chart.geometry) old.chart.root q x y
  obtain ⟨u,full,state,mem,ports⟩ := lookup_runs old _ run same reply
  exact ⟨u,ans,full,state,mem,ports,val⟩

end DCH.Incremental.ResidentBase
