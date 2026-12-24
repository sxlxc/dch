module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactTest
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

/-- The inner edge follows the original upper chain. Both cursors
start from the cache backlink and read the physical neighbor. -/
def DirectLink (f : Heap) (east : Bool) (a b : Loc) :=
  ∃ ca ra rb, f.lookup a.cache = some ca ∧ ca 6 = .ptr a.addr ∧
    f.lookup a.addr = some ra ∧ ra (Wing.link east) = .ptr b.addr ∧
    f.lookup b.addr = some rb ∧ rb 2 = .ptr b.cache

def Link (_pick : Bool) (f : Heap) (east : Bool) (a b : Loc) :=
  DirectLink f east a b

def plain (east : Bool) : Machine := (Step.seqList [
  .copy (high 7) (high 6),.read (high 7) 6 (port 1),
  .read (port 1) (Wing.link east) (port 1),.read (port 1) 2 (high 7)]).toRoutine (port 27)

theorem plain_runs {b : Loc} (cur : At s q) (sub : CertRefine.Seed.Contains f s.heap)
    (edge : DirectLink f east q.b b) :
    ∃ t, (plain east).Runs s t 10 s.size ∧ t.heap = s.heap ∧
      t.reg (port 14) = s.reg (port 14) ∧ At t ⟨q.b,b,q.c,q.d⟩ := by
  obtain ⟨ca,ra,rb,lk,addr,rd,nxt,read,cache⟩ := edge
  obtain ⟨⟨_,p,c,d⟩,nil⟩ := cur
  change s.reg (high 7) = _ at p
  let t := (((s.put (high 6) (.ptr q.b.cache)).put (port 1) (.ptr q.b.addr)).put
    (port 1) (.ptr b.addr)).put (high 7) (.ptr b.cache)
  have run : (plain east).Runs s t 7 s.size := by
    apply (Step.sound _ _ ?_).1
    simp [Step.seqList,Step.exec,t,Store.put,p,sub _ _ lk,addr,sub _ _ rd,nxt,
      sub _ _ read,cache,Exact.high_ne (by decide : (7 : Fin 32) ≠ 6)]
  refine ⟨t,run.mono (by decide) le_rfl,rfl,?_,⟨?_,Function.update_self ..,?_,?_⟩,?_⟩
  · simp only [t,Store.put,Function.update_of_ne (show port 14 ≠ high 7 from (apart _ _).symm),
      Function.update_of_ne (show port 14 ≠ high 6 from (apart _ _).symm),
      Function.update_of_ne (show port 14 ≠ port 1 from Fusion.ports (by decide))]
  all_goals simp (disch := first | apply Fusion.slots_ne;decide | exact apart _ _) [t,Store.put,bankRegs,Fusion.reg_saved,
    high] at c d nil ⊢
  all_goals assumption

end DCH.Unified.Merger.TwoPhaseEngine.Contact
