module

public import DCH.Unified.Merger.MergerReplaceCycle.Shared
import Mathlib.Tactic

/-! Test for a second occurrence using only the base address and the
opposite source. The comparison never reads a caller packet cell. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplaceCycle.Membership
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine
open FingerTree24Mut (Step)
open scoped Classical

variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {p : Point} {s : State} {h f : Rows 10}

private theorem links {xs : List Cell} {raw g : Rows 10} (src : Copy.Source raw (.report 1) xs)
    (chg : Changed raw g) (inc : Seed.Contains g h) : Copy.Source h (.report 1) xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,l,x,y⟩,_,tail⟩ := src
    obtain ⟨v,rd,eq,_⟩ := chg.2 _ _ l
    exact ⟨⟨v,inc _ _ rd,(eq 0 (by decide) (by decide)).trans x,
      (eq 1 (by decide) (by decide)).trans y⟩,trivial,ih tail⟩

private theorem route (rep : MergerRep d dir I loc phi h) (side : Bool) :
    ∃ root r xs, Shared.Route h dir root ∧ h.lookup root = some r ∧
      r (Seed.field side) = head xs ∧ Copy.Source h (.report 1) xs ∧
      Based d xs ∧ xs.map Cell.point = I.side side := by
  obtain ⟨root,A,B,_,_,_,path,load,chg,_,_,_,_,more,headRow⟩ := Shared.coreView rep
  obtain ⟨a,b,rfl,sep,ca,cb⟩ := load.parts
  cases side
  · exact ⟨root,_,A,path,headRow,by simp [Seed.field,directoryRow],
      links (ca.source (fun _ m => Finmap.lookup_union_right
        (fun k => sep _ k (Finmap.mem_keys.mp m)))) chg more,ca.based,ca.points⟩
  exact ⟨root,_,B,path,headRow,by simp [Seed.field,directoryRow],
    links (cb.source (fun _ m => Finmap.lookup_union_left (Finmap.mem_keys.mp m)))
      chg more,cb.based,cb.points⟩

def step : Step regs 10 := .seq (.read 5 0 6)
  (.ifEq 6 2 (.seq (.copy 5 4) (.clear 5)) (.read 5 1 5))
def loop : Code := repeatWhileNeq 5 8 8 (step.toRoutine 8)

private theorem loop_runs {xs : List Cell} {key : ℕ}
    (src : Copy.Source s.heap (.report 1) xs) (start : s.reg 5 = head xs)
    (target : s.reg 2 = .ptr key) (zero : s.reg 8 = .nil) (no : s.reg 4 = .nil) :
    ∃ t, loop.Runs s t (8*xs.length+1) s.size ∧ t.heap = s.heap ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 ∧
      (t.reg 4 = t.reg 8 ↔ key ∉ xs.map Cell.base) := by
  induction xs generalizing s with
  | nil => exact ⟨s,whileNeq_done (start.trans zero.symm),rfl,rfl,rfl,rfl,by simp [no,zero]⟩
  | cons c cs ih =>
    obtain ⟨⟨r,rd,x,y⟩,_,tail⟩ := src
    change s.reg 5 = .ptr c.addr at start
    change r 1 = head cs at y
    have diff : s.reg 5 ≠ s.reg 8 := by simp [start,zero]
    by_cases hit : c.base = key
    · let t := ((s.put 6 (.ptr c.base)).put 4 (.ptr c.addr)).put 5 .nil
      have ev : step.exec s = some t := by
        simp +decide [step,Step.exec,Store.put,start,rd,x,target,hit,t]
      have run : (step.toRoutine 8).Runs s t 6 s.size := (Step.sound _ _ ev).1
      have stop : loop.Runs t t 1 t.size := whileNeq_done (by simp +decide [t,Store.put,zero])
      have sz := run.output_size
      exact ⟨t,(whileNeq_step diff run stop).mono (by simp) (by omega),rfl,
        by simp +decide [t,Store.put,hit,zero]⟩
    let u := (s.put 6 (.ptr c.base)).put 5 (head cs)
    have ev : step.exec s = some u := by
      simp +decide [step,Step.exec,Store.put,start,rd,x,target,hit,y,u]
    have run : (step.toRoutine 8).Runs s u 6 s.size := (Step.sound _ _ ev).1
    obtain ⟨t,go,heap,a,b,top,eq⟩ := ih (s:=u) tail (by simp [u,Store.put])
      (by simp +decide [u,Store.put,target]) (by simp +decide [u,Store.put,zero])
      (by simp +decide [u,Store.put,no])
    have sz := run.output_size
    exact ⟨t,(whileNeq_step diff run go).mono (by simp;omega) (by omega),heap,
      a.trans (by simp +decide [u,Store.put]),b.trans (by simp +decide [u,Store.put]),
      top.trans (by simp +decide [u,Store.put]),by simp [eq,Ne.symm hit]⟩

def beginScan (side : Bool) : Step regs 10 := .seqList [
  .read 0 0 2,.read 9 0 3,.read 3 0 3,.read 3 0 3,.read 3 (Seed.field side) 5,.clear 8,.clear 4]

def routine (side : Bool) : Code := .seq 8 ((beginScan side).toRoutine 8) loop

theorem routine_runs (side : Bool) (rep : MergerRep d dir I loc phi h)
    (exposed : p ∈ I.visible) (heap : s.heap = h ∪ f)
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p)) :
    ∃ t, (routine side).Runs s t (8*(I.side side).length+15) s.size ∧
      t.heap = s.heap ∧ t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 ∧
      (t.reg 4 = t.reg 8 ↔ p ∉ I.side side) := by
  obtain ⟨root,r,xs,⟨i,j,x,y,z,a,b,c,e,l,m⟩,rd,link,src,based,pts⟩ := route rep side
  obtain ⟨v,lk,base⟩ := rep.locator_base p exposed
  have inc : Seed.Contains h s.heap := fun _ _ q => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some q),q]
  let u := ((((((s.put 2 (.ptr (d.base p))).put 3 (.ptr i)).put 3 (.ptr j)).put 3
    (.ptr root)).put 5 (head xs)).put 8 .nil).put 4 .nil
  have ev : (beginScan side).exec s = some u := by
    simp +decide [beginScan,Step.seqList,Step.exec,Store.put,top,cur,inc _ _ a,b,inc _ _ c,e,
      inc _ _ l,m,inc _ _ rd,link,inc _ _ lk,base,u]
  have go : ((beginScan side).toRoutine 8).Runs s u 13 s.size := (Step.sound _ _ ev).1
  have full : Copy.Source u.heap (.report 1) xs := by
    apply reportSource_mono src
    intro q mq
    obtain ⟨_,read,_⟩ := MergerBands.Update.read_report src q mq
    exact (inc _ _ read).trans read.symm
  obtain ⟨t,run,ht,w,k,root',eq⟩ := loop_runs (key:=d.base p) full
    (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
    (by simp +decide [u,Store.put]) (by simp [u,Store.put])
  have len : xs.length = (I.side side).length := by simpa using congrArg List.length pts
  refine ⟨t,(Routine.seq_runs 8 go run).mono (by omega) (by have := go.output_size;omega),
    ht,w.trans (by simp +decide [u,Store.put]),k.trans (by simp +decide [u,Store.put]),
    root'.trans (by simp +decide [u,Store.put]),?_⟩
  rw [eq,← pts]
  apply not_congr
  simp only [List.mem_map]
  constructor
  · rintro ⟨q,mq,hit⟩
    exact ⟨q,mq,rep.base_disjoint.2 (Tie.side_in (d:=side) (pts ▸ List.mem_map_of_mem mq))
      (Tie.visible_point exposed) ((based q mq).symm.trans hit)⟩
  rintro ⟨q,mq,rfl⟩
  exact ⟨q,mq,based q mq⟩

end DCH.Unified.Merger.MergerReplaceCycle.Membership
