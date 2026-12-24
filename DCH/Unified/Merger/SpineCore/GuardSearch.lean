module
public import DCH.Unified.Merger.SpineCore.GuardLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Seek
open Overlay Historical Set GuardIndex Init
open Cross (Stu Model)
open DisjointCoreFront (Across)
variable {τ : Params} {A I : Inputs} {x : Data} {b d mid rev halt : Bool}
  {c : Columns} {z : SiteData} {query : Point} {l r : List SiteData} {w : Word} {n : ℕ}
open ArchivePath (State Port)
variable {s t : State} {base g h f : Heap} {root : ℕ} {tab : IncidentTable}
  {v : Loc} {cur : Word}
variable {save : Reserve}

theorem chain {P Q : Prog} {y : State} {k : ℕ}
    (one : P.Runs s t n s.size) (two : Q.Runs t y k t.size) :
    (Routine.seq 19 P Q).Runs s y (n+1+k) s.size :=
  (Routine.seq_runs 19 one two).mono le_rfl (max_le le_rfl one.output_size)

variable {lo hi : Loc} {a e : Word}

theorem search_runs (wld : World x τ A h) (sp : Split s.heap h f)
    (ml : lo ∈ x.lane b) (mv : v ∈ x.lane b) (mh : hi ∈ x.lane b)
    (pkt : Extract.Packet x h lo v hi s)
    (center : Trace x τ A b true true (v.eval τ) 12 (s.reg 12) cur)
    (lhs : Trace x τ A b false false (lo.eval τ) 25 cur a)
    (rhs : Trace x τ A b false true (hi.eval τ) 25 cur e) :
    ∃ t, search.Runs s t price s.size ∧ t.heap = s.heap ∧ t.reg 31 = s.reg 31 ∧
      t.reg 5 = a ∧ t.reg 6 = e := by
  let u := ((((s.put 21 (s.reg 1)).put 22 (s.reg 3)).put 16 (s.reg 12)).put 17
    (s.reg 2)).put 19 .nil
  have first : setup.exec s = some u := by simp +decide [setup,Step.seqList,Step.exec,Store.put,u]
  have one : (setup.toRoutine 19).Runs s u 16 s.size :=
    (Step.sound _ 19 first).1.mono (by decide) le_rfl
  have start : Cursor u v (.ptr lo.addr,.ptr hi.addr,s.reg 23,s.reg 24,s.reg 31) (s.reg 12) :=
    ⟨rfl,pkt.pivot,rfl,by simp +decide [u,keep,Store.put,pkt.left,pkt.right]⟩
  obtain ⟨i,two,ih,fields,res⟩ := loop_runs wld (s:=u) sp mv start center
  simp only [keep,Prod.mk.injEq] at fields
  let j := (((i.put 23 (i.reg 20)).put 16 (i.reg 20)).put 17 (i.reg 21)).put 19 .nil
  have second : rewind.exec i = some j := by simp +decide [rewind,Step.seqList,Step.exec,Store.put,j]
  have three : (rewind.toRoutine 19).Runs i j 16 i.size :=
    (Step.sound _ 19 second).1.mono (by decide) le_rfl
  have left : Cursor j lo (.ptr lo.addr,.ptr hi.addr,cur,s.reg 24,s.reg 31) cur :=
    ⟨res,fields.1,rfl,by simp +decide [j,keep,Store.put,res,fields]⟩
  have jh : j.heap = s.heap := ih
  obtain ⟨k,four,kh,copy,ans⟩ := loop_runs wld (jh.symm ▸ sp : Split j.heap h f) ml left lhs
  simp only [keep,Prod.mk.injEq] at copy
  let p := (((k.put 24 (k.reg 20)).put 16 (k.reg 23)).put 17 (k.reg 22)).put 19 .nil
  have third : restart.exec k = some p := by simp +decide [restart,Step.seqList,Step.exec,Store.put,p]
  have five : (restart.toRoutine 19).Runs k p 16 k.size :=
    (Step.sound _ 19 third).1.mono (by decide) le_rfl
  have right : Cursor p hi (.ptr lo.addr,.ptr hi.addr,cur,a,s.reg 31) cur :=
    ⟨copy.2.2.1,copy.2.1,rfl,by simp +decide [p,keep,Store.put,ans,copy]⟩
  have ph : p.heap = s.heap := kh.trans jh
  obtain ⟨q,six,qh,reg,stop⟩ := loop_runs wld (ph.symm ▸ sp : Split p.heap h f) mh right rhs
  simp only [keep,Prod.mk.injEq] at reg
  let y := (q.put 5 (q.reg 24)).put 6 (q.reg 20)
  have last : publish.exec q = some y := by simp +decide [publish,Step.exec,Store.put,y]
  have seven : (publish.toRoutine 19).Runs q y 3 q.size := (Step.sound _ 19 last).1
  exact ⟨y,chain one (chain two (chain three (chain four (chain five (chain six seven))))),
    qh.trans ph,reg.2.2.2.2,reg.2.2.2.1,stop⟩

end Seek

end DCH.Unified.Merger.SpineCore
