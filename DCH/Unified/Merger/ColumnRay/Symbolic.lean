module
public import DCH.Unified.Merger.ColumnRay.Registers
public import DCH.Unified.Merger.DisjointCoreFront.ShadowGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open SymbolicApply
structure Query where
  a : Loc
  b : Loc
  c : Loc
  d : Loc

def point (w : Loc) : Query := ⟨w,w,w,w⟩
def Query.ready (q : Query) (f : Rows) :=
  TaggedPointRow f q.a.cache q.a.point ∧ TaggedPointRow f q.b.cache q.b.point ∧
  TaggedPointRow f q.c.cache q.c.point ∧ TaggedPointRow f q.d.cache q.d.point
def Query.loaded (q : Query) (s : StoreCol) :=
  bankRegs s 6 = .ptr q.a.cache ∧ bankRegs s 7 = .ptr q.b.cache ∧
  bankRegs s 8 = .ptr q.c.cache ∧ bankRegs s 9 = .ptr q.d.cache

def test (wall : Bool) (q : Query) (v : Loc) :=
  Shadow.column false v.point q.a.point q.b.point q.c.point (if wall then none else some q.d.point)

def loadArgs : Step R_tp 10 := .seqList [
  .read (port 0) 2 (port 0),.copy (high 6) (port 2),.copy (high 7) (port 3),
  .copy (high 8) (port 4),.copy (high 9) (port 5)]
def compareAt (wall : Bool) : Program := .seq (port 27) (loadArgs.toRoutine (port 27))
  (embed (checkCode (Shadow.columnTest false wall)))
def cmpFee (wall : Bool) := 10+(Shadow.columnTest false wall).cost

variable {s : StoreCol} {q : Query} {v : Loc} {f : Rows}
def TaggedLocator (f : Rows) (v : Loc) :=
  (∃ row, f.lookup v.addr = some row ∧ row 2 = .ptr v.cache) ∧ TaggedPointRow f v.cache v.point

theorem _root_.DCH.Unified.Merger.ColumnRay.Locator.tagged (loc : Locator f v) :
    TaggedLocator f v := ⟨loc.1,_,loc.2,rfl,rfl,rfl⟩

theorem compareTaggedAt_runs (wall : Bool) (ptr : (low s).reg 0 = .ptr v.addr)
    (loc : TaggedLocator f v) (args : q.loaded s) (ready : q.ready f)
    (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (compareAt wall).Runs s t (cmpFee wall) s.size ∧ t.heap = s.heap ∧
      saved t = saved s ∧ (low t).reg 14 = Shadow.bit (test wall q v) := by
  obtain ⟨⟨row,lk,ca⟩,cache⟩ := loc
  let u := ((((s.put (port 0) (.ptr v.cache)).put (port 2) (.ptr q.a.cache)).put
    (port 3) (.ptr q.b.cache)).put (port 4) (.ptr q.c.cache)).put (port 5) (.ptr q.d.cache)
  obtain ⟨a,b,c,d⟩ := args
  change s.reg (port 0) = _ at ptr
  simp only [bankRegs,Fusion.reg_saved] at a b c d
  have prep : (loadArgs.toRoutine (port 27)).Runs s u 9 s.size :=
    (Step.sound _ _ (by simp [loadArgs,Step.seqList,Step.exec,Store.put,high,apart,u,
      ptr,sub _ _ lk,ca,a,b,c,d])).1
  have sv : saved u = saved s := by funext i;simp [Fusion.reg_saved,u,Store.put,apart]
  obtain ⟨_,read,fields⟩ := cache
  have hv : Shadow.Has (base16 (low u)) 0 v.point := ⟨_,_,rfl,sub _ _ read,fields⟩
  obtain ⟨⟨ra,la,fa⟩,⟨rb,lb,fb⟩,⟨rc,lc,fc⟩,⟨rd,ld,fd⟩⟩ := ready
  have ha : Shadow.Has (base16 (low u)) 2 q.a.point := ⟨_,_,rfl,sub _ _ la,fa⟩
  have hb : Shadow.Has (base16 (low u)) 3 q.b.point := ⟨_,_,rfl,sub _ _ lb,fb⟩
  have hc : Shadow.Has (base16 (low u)) 4 q.c.point := ⟨_,_,rfl,sub _ _ lc,fc⟩
  have hd : Shadow.Has (base16 (low u)) 5 q.d.point := ⟨_,_,rfl,sub _ _ ld,fd⟩
  have ret : Shadow.Returns (Shadow.columnTest false wall) (base16 (low u)) (test wall q v) := by
    cases wall
    · exact Shadow.column_exec (r:=some q.d.point) hv ha hb hc hd
    apply Shadow.check_exec polyCmpX (ports:=![4,0]) (ps:=![q.c.point,v.point])
    intro i;fin_cases i
    · exact hc
    exact hv
  obtain ⟨y,run,hy,out,_⟩ := check_runs (s:=low u) ret
  obtain ⟨t,call,e,k⟩ := embed_runs (s:=u) run
  exact ⟨_,(Routine.seq_runs (port 27) prep call).mono le_rfl (max_le le_rfl le_rfl),
    (congrArg Store.heap e).trans hy,k.trans sv,by rw [e];exact out⟩

theorem compareAt_runs (wall : Bool) (ptr : (low s).reg 0 = .ptr v.addr)
    (loc : Locator f v) (args : q.loaded s) (ready : q.ready f)
    (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (compareAt wall).Runs s t (cmpFee wall) s.size ∧ t.heap = s.heap ∧
      saved t = saved s ∧ (low t).reg 14 = Shadow.bit (test wall q v) :=
  compareTaggedAt_runs wall ptr loc.tagged args ready sub

end DCH.Unified.Merger.ColumnRay.Exact
