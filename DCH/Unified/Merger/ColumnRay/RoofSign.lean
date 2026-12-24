module
public import DCH.Unified.Merger.ColumnRay.PaddedCredit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

def sign (w : Bool) (q : Query) (a b : Loc) : Ordering :=
  if w then decidePred polyOrient ![a.point,b.point,q.c.point]
  else decidePred polySideOfMeet ![a.point,b.point,q.a.point,q.b.point,q.c.point,q.d.point]
def signCode (w neg : Bool) :=
  if w then Shadow.check polyOrient ![0,1,4] neg
  else Shadow.check polySideOfMeet ![0,1,2,3,4,5] neg
def prepSign : Step R_tp 10 := .seqList [
  .copy (port 14) (port 18),.read (port 16) 2 (port 0),.read (port 17) 2 (port 1),
  .copy (high 6) (port 2),.copy (high 7) (port 3),
  .copy (high 8) (port 4),.copy (high 9) (port 5)]
def sideCode (w neg : Bool) : Program :=
  .seq (port 27) (prepSign.toRoutine (port 27)) (embed (checkCode (signCode w neg)))
def sideFee (w neg : Bool) := 14+(signCode w neg).cost

variable {s : StoreCol} {q : Query} {a b : Loc} {f : Rows}
theorem sideCode_runs (w neg : Bool) (l : (low s).reg 16 = .ptr a.addr)
    (r : (low s).reg 17 = .ptr b.addr) (la : Locator f a) (lb : Locator f b)
    (args : q.loaded s) (ready : q.ready f) (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (sideCode w neg).Runs s t (sideFee w neg) s.size ∧ Same s t ∧
      (low t).reg 16 = .ptr a.addr ∧ (low t).reg 17 = .ptr b.addr ∧
      (low t).reg 18 = (low s).reg 14 ∧
      (low t).reg 14 = Shadow.bit (Shadow.accepts neg (sign w q a b)) := by
  obtain ⟨⟨_,lk,ca⟩,aa⟩ := la
  obtain ⟨⟨_,rk,cb⟩,bb⟩ := lb
  let v := ((s.put (port 18) (s.reg (port 14))).put (port 0) (.ptr a.cache)).put (port 1) (.ptr b.cache)
  let u := (((v.put (port 2) (.ptr q.a.cache)).put (port 3) (.ptr q.b.cache)).put
    (port 4) (.ptr q.c.cache)).put (port 5) (.ptr q.d.cache)
  obtain ⟨i,j,k,m⟩ := args
  simp only [bankRegs,Fusion.reg_saved] at i j k m
  rw [Fusion.reg_low] at l r
  have prep : (prepSign.toRoutine (port 27)).Runs s u 13 s.size :=
    (Step.sound _ _ (by simp (disch := first | apply Fusion.slots_ne;decide | apply Fusion.ports;decide | exact apart _ _ | exact Fusion.separate _ _) [prepSign,Step.seqList,Step.exec,
      Store.put,high,u,v,l,r,sub _ _ lk,sub _ _ rk,ca,cb,i,j,k,m])).1
  have sv : saved u = saved s := by funext d;simp [Fusion.reg_saved,u,v,Store.put,apart]
  have hl : Shadow.Has (base16 (low u)) 0 a.point := Shadow.has_cache rfl (sub _ _ aa)
  have hr : Shadow.Has (base16 (low u)) 1 b.point := Shadow.has_cache rfl (sub _ _ bb)
  obtain ⟨⟨ra,sa,fa⟩,⟨rb,sb,fb⟩,⟨rc,sc,fc⟩,⟨rd,sd,fd⟩⟩ := ready
  have ha : Shadow.Has (base16 (low u)) 2 q.a.point := ⟨_,_,rfl,sub _ _ sa,fa⟩
  have hb : Shadow.Has (base16 (low u)) 3 q.b.point := ⟨_,_,rfl,sub _ _ sb,fb⟩
  have hc : Shadow.Has (base16 (low u)) 4 q.c.point := ⟨_,_,rfl,sub _ _ sc,fc⟩
  have hd : Shadow.Has (base16 (low u)) 5 q.d.point := ⟨_,_,rfl,sub _ _ sd,fd⟩
  have ret : Shadow.Returns (signCode w neg) (base16 (low u)) (Shadow.accepts neg (sign w q a b)) := by
    cases w
    · apply Shadow.check_exec polySideOfMeet (ports:=![0,1,2,3,4,5])
        (ps:=![a.point,b.point,q.a.point,q.b.point,q.c.point,q.d.point])
      intro z;fin_cases z <;> first | exact hl | exact hr | exact ha | exact hb | exact hc | exact hd
    apply Shadow.check_exec polyOrient (ports:=![0,1,4]) (ps:=![a.point,b.point,q.c.point])
    intro z;fin_cases z <;> first | exact hl | exact hr | exact hc
  obtain ⟨y,run,hy,out,keep⟩ := check_runs (s:=low u) ret
  obtain ⟨t,call,e,kt⟩ := embed_runs (s:=u) run
  refine ⟨_,(Routine.seq_runs _ prep call).mono le_rfl (max_le le_rfl le_rfl),
    ⟨(congrArg Store.heap e).trans hy,funext fun _ => congrFun (kt.trans sv) _⟩,?_⟩
  rw [e,keep 16 (by decide),keep 17 (by decide),keep 18 (by decide),out]
  simp (disch := first | apply Fusion.slots_ne;decide | apply Fusion.ports;decide | exact apart _ _ | exact Fusion.separate _ _) [Fusion.reg_low,u,v,Store.put,l,r]

end DCH.Unified.Merger.ColumnRay.Exact
