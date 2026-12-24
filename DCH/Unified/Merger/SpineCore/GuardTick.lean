module
public import DCH.Unified.Merger.SpineCore.GuardCompare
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

def act (mid d rev halt : Bool) : Op :=
  if halt then .seq (if takeNext mid d rev then .read 16 8 20 else .copy 16 20) (.clear 16)
  else .read 16 (if d then 8 else 7) 16

def finish (mid d rev : Bool) : Op := .ifEq 14 19 (act mid d rev mid) (act mid d rev (!mid))

def result (mid d rev : Bool) (z : SiteData) (r : List SiteData) : Word :=
  if takeNext mid d rev then head r else .ptr z.addr

def After (t : State) (v : Loc) (save : Reserve) (halt : Bool) (out next : Word) :=
  if halt then Cursor t v save .nil ∧ t.reg 20 = out else Cursor t v save next

theorem finish_runs (ov : SpineOverlay x g h) (sp : Split s.heap h f)
    (cut : spine x = l ++ z::r) (now : Cursor s v save (.ptr z.addr))
    (val : s.reg 14 = Shadow.bit (halt != mid)) (d rev : Bool) :
    ∃ t, ((finish mid d rev).toRoutine 19).Runs s t 10 s.size ∧ t.heap = s.heap ∧
      After t v save halt (result mid d rev z r) (follow d l r) := by
  obtain ⟨_,lk,prev,next⟩ := ov.links _ _ _ cut
  have eq : (finish mid d rev).exec s = (act mid d rev halt).exec s := by
    cases halt <;> cases mid <;> simp [finish,Step.exec,val,Shadow.bit,now.nil]
  have done_ {u : State} (ev : (act mid d rev halt).exec s = some u) :
      ((finish mid d rev).toRoutine 19).Runs s u 10 s.size := by
    have go := (Step.sound _ 19 (eq.trans ev)).1
    exact go.mono (by cases d <;> cases rev <;> cases mid <;> decide)
      (by rw [show (finish mid d rev).allocs = 0 by cases d <;> cases rev <;> cases mid <;> decide,
        Nat.add_zero])
  cases halt
  · refine ⟨s.put 16 (follow d l r),done_ ?_,rfl,⟨rfl,now.addr,now.nil,now.fields⟩⟩
    cases d <;> simp [act,Step.exec,now.site,sp.read lk,next,prev,follow,head,front,backPtr]
  refine ⟨(s.put 20 (result mid d rev z r)).put 16 .nil,done_ ?_,rfl,
    ⟨⟨rfl,now.addr,now.nil,now.fields⟩,rfl⟩⟩
  cases e : takeNext mid d rev <;>
    simp [act,Step.exec,now.site,sp.read lk,next,head,front,result,e]

def arm (mid d rev : Bool) : Prog :=
  .seq 19 (compareAt mid d rev) ((finish mid d rev).toRoutine 19)

def tick (mid d : Bool) : Prog := .seq 19 ((prepare d).toRoutine 19)
  (.branch (.equal 1 2) (arm mid d true) (arm mid d false))

def rate (mid d : Bool) := 16 + 1 + (max (cost mid d true) (cost mid d false) + 1 + 10 + 1)

theorem tick_runs (wld : World x τ A h) (sp : Split s.heap h f)
    (mv : v ∈ x.lane b) (cut : spine x = l ++ z::r)
    (input : Cursor s v save (.ptr z.addr)) (test : Test τ A b mid d (v.eval τ) z halt rev) :
    ∃ t, (tick mid d).Runs s t (rate mid d) s.size ∧ t.heap = s.heap ∧
      After t v save halt (result mid d rev z r) (follow d l r) := by
  obtain ⟨u,y,pre,branch,go,heap,now,val⟩ := dispatch wld sp (by simp [cut]) mv input test
  obtain ⟨_,_,_,_,_,_,_,ov,_⟩ := wld.data
  obtain ⟨t,run,hp,out⟩ := finish_runs ov (heap.symm ▸ sp : Split y.heap h f) cut now val d rev
  have chosen : (if rev then arm mid d true else arm mid d false) = arm mid d rev := by
    cases rev <;> rfl
  have step := Routine.branch_runs (P:=arm mid d true) (Q:=arm mid d false) branch
    (by rw [chosen];exact Routine.seq_runs 19 go run :
      (if rev then arm mid d true else arm mid d false).Runs u t (cost mid d rev + 1 + 10)
        (max u.size y.size))
  refine ⟨_,(Routine.seq_runs 19 pre step).mono ?_ ?_,hp.trans heap,out⟩
  · have le : cost mid d rev ≤ max (cost mid d true) (cost mid d false) := by
      cases rev <;> simp
    unfold rate;omega
  have := pre.output_size
  have := go.output_size
  omega

end Seek

end DCH.Unified.Merger.SpineCore
