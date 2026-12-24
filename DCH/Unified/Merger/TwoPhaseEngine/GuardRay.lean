module
public import DCH.Unified.Merger.TwoPhaseEngine.ShootGeneral
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay CertRefine PerturbCmp FingerTree24Mut
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {cur guard : Word} {s : State} {vs paid : List Loc} {out : Line}

/-- Keep the two ends of the pivot edge across shortcut selection. -/
def remember : Step R_tp 10 :=
  .seq (.copy (high 12) (high 16)) (.copy (high 13) (high 17))

theorem remember_runs {a b : ColumnRay.Shot} {l r : Word}
    (west : Exact.Target s a true l) (east : Exact.Target s b false r) :
    ∃ t, (remember.toRoutine (port 27)).Runs s t 3 s.size ∧ t.heap = s.heap ∧
      Exact.Target t a true l ∧ Exact.Target t b false r ∧
      bankRegs t 16 = l ∧ bankRegs t 17 = r := by
  let t := (s.put (high 16) l).put (high 17) r
  have left : s.reg (high 12) = l := west.2
  have right : s.reg (high 13) = r := east.2
  have ev : remember.exec s = some t := by
    simp (disch := apply Exact.high_ne; decide) [remember,Step.exec,Store.put,t,left,right]
  refine ⟨_,(Step.sound _ _ ev).1,rfl,?_⟩
  simp (disch := apply Fusion.slots_ne;decide) only [Exact.Target,bankRegs,Fusion.reg_saved,high,
    sitePort,Exact.pivot,ite_true,Bool.false_eq_true,ite_false,t,Store.put,Function.update_of_ne,
    Function.update_self] at west east ⊢
  exact ⟨west,east,by simp,by simp⟩

def guardPort (back : Bool) : Fin 32 := if back then 17 else 16

/-- Restore the cursor on the pivot side of the child. The line keeps
the actual hit, which may lie strictly outside the child's interval. -/
def guardRay (back : Bool) : Machine :=
  .seq (port 27) (Exact.fireAt back)
    ((Step.write (high (sitePort back)) (outer back) (high (guardPort back))).toRoutine (port 27))

theorem Route.guard_runs (route : Route x sd τ f c j back cur vs paid out)
    (p : Setup x sd τ f c j back) (pr : Present s.heap j back) (inc : Seed.Contains f s.heap)
    (aim : Exact.Target s j back cur) (atGuard : bankRegs s (guardPort back) = guard) :
    ∃ t k, (guardRay back).Runs s t k s.size ∧ saved t = saved s ∧
      Changes (j.cells back) s.heap t.heap ∧ ColumnRay.Done x sd τ c j back t.heap ∧
      field t.heap j.site.addr 7 = j.startL back guard ∧
      field t.heap j.site.addr 8 = j.startR back guard ∧
      t.heap.lookup j.line.addr = some (lineRow out) ∧ k ≤ C_slice * (paid.length + 4) + 93 := by
  obtain ⟨u,k,fire,keep,chg,done_,line,other,bill⟩ := route.run p pr inc aim
  have addr : u.reg (high (sitePort back)) = .ptr j.site.addr :=
    (congrFun (bank_keep keep) _).trans aim.1
  have word : u.reg (high (guardPort back)) = guard :=
    (congrFun (bank_keep keep) _).trans atGuard
  obtain ⟨a,b,rt,l,r,rd,bd,ln,hit,ori⟩ := done_
  let z := Scan.finished j.site back j.line a b rt
  let row := siteRow z j.p j.q (j.startL back guard) (j.startR back guard) j.work
  have eq : Function.update (siteRow z j.p j.q l r j.work) (outer back) guard = row := by
    rw [field,rd] at other
    cases back
    · change r = j.r at other
      subst r
      funext i;fin_cases i <;> rfl
    change l = j.l at other
    subst l
    funext i;fin_cases i <;> rfl
  let t : State := ⟨u.reg,u.heap.insert j.site.addr row⟩
  have ev : (Step.write (high (sitePort back)) (outer back) (high (guardPort back))).exec u =
      some t := by
    rw [Step.exec_write _ _ _ addr rd,word,eq]
  have run := (Step.sound _ (port 27) ev).1
  have hd : t.heap.lookup j.site.addr = some row := Finmap.lookup_insert _
  have same : t.heap.lookup j.line.addr = u.heap.lookup j.line.addr :=
    Finmap.lookup_insert_of_ne _ p.head.symm
  refine ⟨_,_,(Routine.seq_runs (port 27) fire run).mono le_rfl (max_le le_rfl fire.output_size),
    keep,chg.write (by simp [Shot.cells]) (Finmap.mem_of_lookup_eq_some pr.site) _,
    ⟨a,b,rt,_,_,hd,?_,same.trans ln,hit,ori⟩,?_,?_,same.trans line,by change k+1+1 ≤ _;omega⟩
  · exact (Finmap.lookup_insert_of_ne _ p.apart.symm).trans bd
  · rw [field,hd];rfl
  rw [field,hd];rfl

end DCH.Unified.Merger.TwoPhaseEngine.Wing
