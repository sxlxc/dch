module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Outer
import Mathlib.Tactic

/-! Place the two inward edges in the search registers. A crossing already stores both endpoints. A selection supplies the vertex and needs one step in the search direction. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : State} {frame : Heap} {q : Exact.Query} {a b c d : Loc}
  {back wall : Bool}

def face (back wall : Bool) : Step R_tp 10 :=
  if wall then .seqList [
    .read (high 6) 6 (high 7), .read (high 7) (Wing.link (!back)) (high 7),
    .read (high 7) 2 (high 7)]
  else if back then .seqList [
    .copy (high 6) (high 8),.copy (high 7) (high 6),.copy (high 8) (high 7)]
  else .copy (high 6) (high 6)

def finish (back : Bool) : Step R_tp 10 := .seqList [
  .copy (high (if back then 13 else 12)) (high 8),
  .copy (high (if back then 12 else 13)) (high 9)]

def mount (back wall : Bool) : Machine :=
  (.seq (face back wall) (finish back) : Step R_tp 10).toRoutine (port 27)

def Facing (back wall : Bool) (q : Exact.Query) (a b : Loc) :=
  if wall then q.a = a
  else if back then q.a = b ∧ q.b = a else q.a = a ∧ q.b = b

private theorem face_exec (load : q.loaded s) (match_ : Facing back wall q a b)
    (step : DirectLink frame (!back) a b) (sub : Contains frame s.heap) :
    ∃ t, (face back wall).exec s = some t ∧ t.heap = s.heap ∧
      bankRegs t 6 = .ptr a.cache ∧ bankRegs t 7 = .ptr b.cache ∧
      ∀ i : Fin 32, 12 ≤ i.val → bankRegs t i = bankRegs s i := by
  obtain ⟨aa,bb,_⟩ := load
  simp only [bankRegs,Fusion.reg_saved] at aa bb
  cases wall
  · cases back
    · obtain ⟨left,right⟩ := (show q.a = a ∧ q.b = b from match_)
      refine ⟨s.put (high 6) (.ptr a.cache),?_,rfl,?_,?_,?_⟩
      all_goals simp (disch := apply Fusion.slots_ne; decide) [face,Step.exec,Store.put,high,
        bankRegs,Fusion.reg_saved,aa,bb,left,right]
      all_goals intro i hi; simp (disch := apply Fusion.slots_ne; simp [laneReg]; omega) only [Function.update_of_ne]
    obtain ⟨left,right⟩ := (show q.a = b ∧ q.b = a from match_)
    refine ⟨((s.put (high 8) (.ptr b.cache)).put (high 6) (.ptr a.cache)).put
      (high 7) (.ptr b.cache),?_,rfl,?_,?_,?_⟩
    all_goals simp (disch := apply Fusion.slots_ne; decide) [face,Step.seqList,Step.exec,
      Store.put,high,bankRegs,Fusion.reg_saved,aa,bb,left,right]
    all_goals intro i hi; simp (disch := apply Fusion.slots_ne; simp [laneReg]; omega) only [Function.update_of_ne]
  have left : q.a = a := match_
  obtain ⟨_,_,_,lk,addr,rd,nxt,read,cache⟩ := step
  refine ⟨((s.put (high 7) (.ptr a.addr)).put (high 7) (.ptr b.addr)).put
    (high 7) (.ptr b.cache),?_,rfl,?_,?_,?_⟩
  all_goals simp (disch := apply Fusion.slots_ne; decide) [face,Step.seqList,Step.exec,
    Store.put,high,bankRegs,Fusion.reg_saved,aa,left,sub _ _ lk,addr,sub _ _ rd,nxt,sub _ _ read,cache]
  all_goals intro i hi; simp (disch := apply Fusion.slots_ne; simp [laneReg]; omega) only [Function.update_of_ne]

theorem mount_runs (pair : Pair s q back c d) (match_ : Facing back wall q a b)
    (step : DirectLink frame (!back) a b) (sub : Contains frame s.heap) :
    ∃ t, (mount back wall).Runs s t 9 s.size ∧ t.heap = s.heap ∧ At t ⟨a,b,c,d⟩ := by
  obtain ⟨u,run,hp,one,two,keep⟩ := face_exec pair.loaded match_ step sub
  have near := (keep _ (by split <;> decide : 12 ≤ (if back then (13 : Fin 32) else 12).val)).trans pair.first
  have far := (keep _ (by split <;> decide : 12 ≤ (if back then (12 : Fin 32) else 13).val)).trans pair.second
  have nil := (keep 15 (by decide)).trans pair.zero
  simp only [bankRegs,Fusion.reg_saved] at one two near far nil
  let t := (u.put (high 8) (.ptr c.cache)).put (high 9) (.ptr d.cache)
  have exec : (Step.seq (face back wall) (finish back)).exec s = some t := by
    cases back <;> simp (disch := apply Fusion.slots_ne; decide)
      [Step.exec,run,finish,Step.seqList,high,t,Store.put] at near far ⊢ <;> simp [near,far]
  refine ⟨t,(Step.sound _ _ exec).1.mono ?_ ?_,hp,?_⟩
  · cases back <;> cases wall <;> decide
  · cases back <;> cases wall <;> exact le_rfl
  simp (disch := apply Fusion.slots_ne; decide) [At,Exact.Query.loaded,t,Store.put,high,
    bankRegs,Fusion.reg_saved,one,two,nil]

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
