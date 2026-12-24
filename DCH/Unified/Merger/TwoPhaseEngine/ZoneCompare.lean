module
public import DCH.Unified.Merger.TwoPhaseEngine.LaneCoverage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open ColumnRay SymbolicApply FingerTree24Mut
namespace Zone
variable {s : State} {q : Exact.Query} {v : Loc} {h : Heap}

def compare (west wall : Bool) (q : Exact.Query) (v : Loc) :=
  Shadow.column west v.point q.a.point q.b.point q.c.point (if wall then none else some q.d.point)

theorem compare_iff {west wall : Bool} {τ : Params} {z : Point}
    (geo : if wall then q.c.eval τ = z else Exact.Intersection q τ z)
    (sign : Exact.XSign wall q τ v) :
    compare west wall q v = true ↔ Across west (v.eval τ) z := by
  cases wall
  · obtain ⟨den,rfl⟩ := (show Exact.Intersection q τ z from geo)
    simp only [Exact.XSign,Bool.false_eq_true,↓reduceIte] at sign
    rw [eval_polyMeetXVsPt (fun i => (![q.a.point,q.b.point,q.c.point,q.d.point,v.point] i).eval τ)
      den] at sign
    simp only [compare,Bool.false_eq_true,↓reduceIte,Shadow.column,accepts_scaled sign den]
    cases west <;> simp [Across,Loc.eval,Exact.meet,sub_nonneg]
  obtain rfl := (show q.c.eval τ = z from geo)
  change Perturb.HasSign _ ((q.c.eval τ).1 - (v.eval τ).1) at sign
  simp only [compare,↓reduceIte,Shadow.column,accepts_sign sign]
  cases west <;> simp [Across,sub_nonneg]

def load (i : Fin 32) : Step R_tp 10 := .seqList [
  .copy (port 0) (port 29),.copy (high i) (port 0),.copy (high 6) (port 2),
  .copy (high 7) (port 3),.copy (high 8) (port 4),.copy (high 9) (port 5)]
def test (west wall : Bool) (i : Fin 32) : Machine :=
  .seq (port 27) ((load i).toRoutine (port 27))
    (.seq (port 27) (embed (checkCode (Shadow.columnTest west wall)))
      ((Step.copy (port 29) (port 0)).toRoutine (port 27)))
def cost (west wall : Bool) := 14 + (Shadow.columnTest west wall).cost

structure Keeps (s t : State) : Prop where
  heap : t.heap = s.heap
  bank : bankRegs t = bankRegs s
  root : (low t).reg 0 = (low s).reg 0
  upper : ∀ j : Fin 32, 16 ≤ j.val → j ≠ 29 → (low t).reg j = (low s).reg j

theorem test_runs (west wall : Bool) (i : Fin 32) (ptr : bankRegs s i = .ptr v.cache)
    (cache : TaggedPointRow h v.cache v.point) (args : q.loaded s) (ready : q.ready h)
    (sub : CertRefine.Seed.Contains h s.heap) :
    ∃ t, (test west wall i).Runs s t (cost west wall) s.size ∧ Keeps s t ∧
      (low t).reg 14 = Shadow.bit (compare west wall q v) := by
  let a := ((s.put (port 29) (s.reg (port 0))).put (port 0) (.ptr v.cache)).put
    (port 2) (.ptr q.a.cache)
  let u := ((a.put (port 3) (.ptr q.b.cache)).put (port 4) (.ptr q.c.cache)).put
    (port 5) (.ptr q.d.cache)
  obtain ⟨pa,pb,pc,pd⟩ := args
  simp only [bankRegs,Fusion.reg_saved] at pa pb pc pd ptr
  have prep : ((load i).toRoutine (port 27)).Runs s u 11 s.size :=
    (Step.sound _ _ (by simp [load,Step.seqList,Step.exec,Store.put,high,apart,u,a,
      ptr,pa,pb,pc,pd])).1
  have sv : saved u = saved s := by funext j;simp [Fusion.reg_saved,u,a,Store.put,apart]
  obtain ⟨_,lk,fields⟩ := cache
  have hv : Shadow.Has (base16 (low u)) 0 v.point := ⟨_,_,rfl,sub _ _ lk,fields⟩
  obtain ⟨⟨ra,la,fa⟩,⟨rb,lb,fb⟩,⟨rc,lc,fc⟩,⟨rd,ld,fd⟩⟩ := ready
  have ha : Shadow.Has (base16 (low u)) 2 q.a.point := ⟨_,_,rfl,sub _ _ la,fa⟩
  have hb : Shadow.Has (base16 (low u)) 3 q.b.point := ⟨_,_,rfl,sub _ _ lb,fb⟩
  have hc : Shadow.Has (base16 (low u)) 4 q.c.point := ⟨_,_,rfl,sub _ _ lc,fc⟩
  have hd : Shadow.Has (base16 (low u)) 5 q.d.point := ⟨_,_,rfl,sub _ _ ld,fd⟩
  have ret : Shadow.Returns (Shadow.columnTest west wall) (base16 (low u)) (compare west wall q v) := by
    cases wall
    · exact Shadow.column_exec (r:=some q.d.point) hv ha hb hc hd
    apply Shadow.check_exec polyCmpX (ports:=![4,0]) (ps:=![q.c.point,v.point])
    intro j;fin_cases j
    · exact hc
    exact hv
  obtain ⟨y,run,hy,out,keep⟩ := check_runs (s:=low u) ret
  obtain ⟨t,call,e,k⟩ := embed_runs (s:=u) run
  let z := t.put (port 0) (t.reg (port 29))
  have copy : ((Step.copy (port 29) (port 0)).toRoutine (port 27)).Runs t z 1 t.size :=
    (Step.sound _ _ rfl).1
  have go := Routine.seq_runs (port 27) prep (Routine.seq_runs (port 27) call copy)
  refine ⟨z,go.mono (by unfold cost;omega) (max_le le_rfl (max_le le_rfl call.output_size)),
    ⟨(congrArg Store.heap e).trans hy,?_,?_,?_⟩,?_⟩
  · funext j
    exact (Function.update_of_ne (apart _ _) ..).trans (congrFun (k.trans sv) _)
  · change (low t).reg 29 = _
    rw [e,keep 29 (by decide)];rfl
  · intro j le ne
    have h : (low z).reg j = (low t).reg j :=
      Function.update_of_ne (Fusion.ports (by omega)) ..
    rw [h,e,keep j le,Fusion.reg_low,Fusion.reg_low]
    simp (disch := apply Fusion.ports;omega) [u,a,Store.put]
  change (low t).reg 14 = _
  rw [e];exact out

end Zone

end DCH.Unified.Merger.TwoPhaseEngine
