module
public import DCH.Unified.Merger.TwoPhaseEngine.WingWalk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

/-- The two directed edges are (a,b) and (c,d). First compare their far
ends. At the nearer endpoint, test whether the first chain remains above. -/
def code (east : Bool) : Option Bool → Shadow.Code
  | none => Shadow.check polyCmpX ![1,3] east
  | some true => Shadow.check polyOrient ![2,3,1] (!east)
  | some false => Shadow.check polyOrient ![0,1,3] east

def bit (east : Bool) (q : Exact.Query) : Option Bool → Bool
  | none => Shadow.accepts east (decidePred polyCmpX ![q.b.point,q.d.point])
  | some true => Shadow.accepts (!east) (decidePred polyOrient ![q.c.point,q.d.point,q.b.point])
  | some false => Shadow.accepts east (decidePred polyOrient ![q.a.point,q.b.point,q.d.point])

def load : Step R_tp 10 := .seqList [
  .copy (high 6) (port 0),.copy (high 7) (port 1),
  .copy (high 8) (port 2),.copy (high 9) (port 3)]

def test (east : Bool) (mode : Option Bool) : Machine :=
  .seq (port 27) (load.toRoutine (port 27)) (embed (checkCode (code east mode)))

def fee (east : Bool) (mode : Option Bool) := 8 + (code east mode).cost

def At (s : State) (q : Exact.Query) := q.loaded s ∧ bankRegs s 15 = .nil

theorem test_runs (east : Bool) (mode : Option Bool) (cur : At s q)
    (ready : q.ready f) (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (test east mode).Runs s t (fee east mode) s.size ∧ t.heap = s.heap ∧
      bankRegs t = bankRegs s ∧ (t.reg (port 14) = t.reg (high 15) ↔ bit east q mode = false) := by
  let u := (((s.put (port 0) (.ptr q.a.cache)).put (port 1) (.ptr q.b.cache)).put
    (port 2) (.ptr q.c.cache)).put (port 3) (.ptr q.d.cache)
  obtain ⟨⟨a,b,c,d⟩,nil⟩ := cur
  simp only [bankRegs,Fusion.reg_saved] at a b c d
  have prep : (load.toRoutine (port 27)).Runs s u 7 s.size :=
    (Step.sound _ _ (by simp [load,Step.seqList,Step.exec,Store.put,high,apart,u,a,b,c,d])).1
  have sv : saved u = saved s := by funext j;simp [Fusion.reg_saved,u,Store.put,apart]
  obtain ⟨⟨_,la,fa⟩,⟨_,lb,fb⟩,⟨_,lc,fc⟩,⟨_,ld,fd⟩⟩ := ready
  have ha : Shadow.Has (base16 (low u)) 0 q.a.point := ⟨_,_,rfl,sub _ _ la,fa⟩
  have hb : Shadow.Has (base16 (low u)) 1 q.b.point := ⟨_,_,rfl,sub _ _ lb,fb⟩
  have hc : Shadow.Has (base16 (low u)) 2 q.c.point := ⟨_,_,rfl,sub _ _ lc,fc⟩
  have hd : Shadow.Has (base16 (low u)) 3 q.d.point := ⟨_,_,rfl,sub _ _ ld,fd⟩
  have ret : Shadow.Returns (code east mode) (base16 (low u)) (bit east q mode) := by
    rcases mode with _|(_|_)
    · apply Shadow.check_exec polyCmpX (ports:=![1,3]) (ps:=![q.b.point,q.d.point])
      intro j;fin_cases j
      · exact hb
      exact hd
    · apply Shadow.check_exec polyOrient (ports:=![0,1,3]) (ps:=![q.a.point,q.b.point,q.d.point])
      intro j;fin_cases j
      · exact ha
      · exact hb
      exact hd
    apply Shadow.check_exec polyOrient (ports:=![2,3,1]) (ps:=![q.c.point,q.d.point,q.b.point])
    intro j;fin_cases j
    · exact hc
    · exact hd
    exact hb
  obtain ⟨_,run,hp,out,_⟩ := check_runs (s:=low u) ret
  obtain ⟨t,call,e,k⟩ := embed_runs (s:=u) run
  have bank : bankRegs t = bankRegs s := funext fun _ => congrFun (k.trans sv) _
  have zero : t.reg (high 15) = .nil := (congrFun bank 15).trans nil
  refine ⟨_,(Routine.seq_runs (port 27) prep call).mono (by unfold fee;omega)
    (max_le le_rfl le_rfl),(congrArg Store.heap e).trans hp,bank,?_⟩
  rw [zero,←Fusion.reg_low,e,out]
  simp [Shadow.bit]

end DCH.Unified.Merger.TwoPhaseEngine.Contact
