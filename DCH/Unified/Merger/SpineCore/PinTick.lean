module
public import DCH.Unified.Merger.SpineCore.PinWrite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Pin
open Axis
variable {x : Data} {g h f base k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {A I : Inputs} {v : Loc} {z : SiteData} {d : Bool}
  {vs : List Loc} {zs : List SiteData}
variable {s y : Machine} {a b head_ : Word}

def advance : Op := .read 19 8 19
def stop : Op := .clear 18
def output : Program := .seq 20 (test false) (.seq 20 (guarded.toRoutine 20) (visit.toRoutine 20))
def nextStep : Program := .branch (.equal 14 20) output (advance.toRoutine 20)
def tick : Program := .branch (.equal 19 20) (stop.toRoutine 20) (.seq 20 (test true) nextStep)
def scan : Program := repeatWhileNeq 18 20 20 tick
def rate := 60 + cost true + cost false

theorem pay : 3 + 1 + cost true + 1 + (3 + 1 + cost false + 1 + 36 + 1) + 1 ≤ rate ∧
    3 + 1 + cost true + 1 + (1 + 1) + 1 ≤ rate ∧ 2 ≤ rate := by
  unfold rate;omega

theorem output_runs (live : LiveGraph x r base g tab) (sv : Survey x r g τ c)
    (st : State x g h) (sp : Split s.heap h f) {pre : List Loc}
    (cut : x.lane d = pre ++ v::vs) (mz : z ∈ spine x)
    (cur : Cursor s a b head_ (v::vs) (z::zs)) :
    ∃ u, output.Runs s u (3 + 1 + cost false + 1 + 36) s.size ∧
      Cursor u a b head_ vs (z::zs) ∧ u.heap = mark x τ c s.heap v z := by
  have mv : v ∈ x.lane d := by simp [cut]
  obtain ⟨y,go,eq,now,val⟩ := test_runs live sv st sp (inAll mv) mz cur false
  have part : Split y.heap h f := eq.symm ▸ sp
  obtain ⟨_,lk,nxt,_,p⟩ := Ends.read (s:=y.base (R:=16) (K:=19)) live st.toMask part cut
  obtain ⟨_,rd,_⟩ := st.caches _ (inAll mv)
  obtain ⟨w,seen,after_,hp,flag⟩ := guarded_runs live st part sv mz cut now
  have val' : w.reg 14 = Shadow.bit (decide ((Enabled x v ∧ v.side ≠ z.polarity) ∧ c.lo z ≤ (v.eval τ).1)) := by
    change y.reg 14 = Shadow.bit (decide (c.lo z ≤ (v.eval τ).1)) at val
    by_cases hit : Enabled x v ∧ v.side ≠ z.polarity <;> simp [flag,hit,val,Shadow.bit]
  obtain ⟨u,run,out,heap⟩ := visit_runs after_ val' (hp.symm ▸ lk) nxt p (hp.symm ▸ (part.read rd))
  have prep : (guarded.toRoutine 20).Runs y w 25 y.size :=
    (Step.sound _ _ seen).1.mono (by decide) le_rfl
  have body := Routine.seq_runs 20 prep run
  have join := Routine.seq_runs 20 go body
  exact ⟨_,join.mono (by omega) (by have := prep.output_size;have := go.output_size;omega),
    out,by rw [heap,hp,eq]⟩

def Outcome (x : Data) (τ : Params) (c : Columns) (s y : Machine) (a b head_ : Word)
    (v : Loc) (vs : List Loc) (z : SiteData) (zs : List SiteData) :=
  if c.hi z ≤ (v.eval τ).1 then Cursor y a b head_ (v::vs) zs ∧ y.heap = s.heap
  else Cursor y a b head_ vs (z::zs) ∧ y.heap = mark x τ c s.heap v z

theorem tick_runs (live : LiveGraph x r base g tab) (sv : Survey x r g τ c)
    (st : State x g h) (sp : Split s.heap h f) {pre : List Loc} {l : List SiteData}
    (cut : x.lane d = pre ++ v::vs) (chain : spine x = l ++ z::zs)
    (cur : Cursor s a b head_ (v::vs) (z::zs)) :
    ∃ u, tick.Runs s u rate s.size ∧ Outcome x τ c s u a b head_ v vs z zs := by
  have mv : v ∈ x.lane d := by simp [cut]
  have mz : z ∈ spine x := by simp [chain]
  have zp : s.reg 19 = .ptr z.addr := cur.site
  have guard : (Comparison.equal 19 20).target s = some false := by
    simp [Comparison.target,zp,cur.nil]
  obtain ⟨y,go,eq,now,val⟩ := test_runs live sv st sp (inAll mv) mz cur true
  change y.reg 14 = Shadow.bit (decide (c.hi z ≤ (v.eval τ).1)) at val
  have part : Split y.heap h f := eq.symm ▸ sp
  by_cases past : c.hi z ≤ (v.eval τ).1
  · have branch : (Comparison.equal 14 20).target y = some false := by
      simp [Comparison.target,val,past,Shadow.bit,now.nil]
    obtain ⟨_,lk,_,nxt⟩ := st.links l z zs chain
    have word : y.reg 19 = .ptr z.addr := now.site
    let u := y.put 19 (ptr zs)
    have ev : advance.exec y = some u := by
      simp [advance,Step.exec,word,part.read lk,nxt,u,ptr,front]
    have one : nextStep.Runs y u (1+1) (max y.size y.size) :=
      Routine.branch_runs (P:=output) (Q:=advance.toRoutine 20) branch (Step.sound _ 20 ev).1
    have step := Routine.branch_runs (P:=stop.toRoutine 20) (Q:=.seq 20 (test true) nextStep)
      guard (Routine.seq_runs 20 go one)
    exact ⟨_,step.mono pay.2.1 (by have := go.output_size;omega),
      by rw [Outcome,ite_eq_left past];exact ⟨⟨now.tape,now.root,now.lane,rfl,now.nil,now.head⟩,eq⟩⟩
  have branch : (Comparison.equal 14 20).target y = some true := by
    simp [Comparison.target,val,Shadow.bit,now.nil,lt_of_not_ge past]
  obtain ⟨u,run,out,hp⟩ := output_runs live sv st part cut mz now
  have one := Routine.branch_runs (P:=output) (Q:=advance.toRoutine 20) branch run
  have step := Routine.branch_runs (P:=stop.toRoutine 20) (Q:=.seq 20 (test true) nextStep)
    guard (Routine.seq_runs 20 go one)
  exact ⟨_,step.mono pay.1 (by have := go.output_size;omega),
    by rw [Outcome,ite_eq_right past];exact ⟨out,by rw [hp,eq]⟩⟩

end Pin

end DCH.Unified.Merger.SpineCore.Init
