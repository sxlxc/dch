module
public import DCH.Unified.Merger.SpineCore.PinResult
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

def budget (n : ℕ) := (rate+2)*n+5

structure Finished (s : Machine) (a b head_ : Word) : Prop where
  tape : s.reg 16 = a
  root : s.reg 17 = b
  head : s.reg 21 = head_

theorem more {n : ℕ} {u : Machine} (ne : s.reg 18 ≠ s.reg 20)
    (go : tick.Runs s y rate s.size) (rest : scan.Runs y u (budget n) y.size) :
    scan.Runs s u (budget (n+1)) s.size := by
  apply (whileNeq_step ne go rest).mono
  · rw [budget,budget,Nat.mul_succ];omega
  have := go.output_size
  omega

theorem scan_runs (live : LiveGraph x r base g tab) (sv : Survey x r g τ c)
    (n : ℕ) {pre : List Loc} {l : List SiteData}
    (cut : x.lane d = pre ++ vs) (chain : spine x = l ++ zs)
    (st : State x g h) (sp : Split s.heap h f) (cur : Cursor s a b head_ vs zs)
    (fuel : vs.length + zs.length ≤ n) :
    ∃ u k, scan.Runs s u (budget n) s.size ∧ Finished u a b head_ ∧
      State x g k ∧ Split u.heap k f ∧ Result x τ c h k vs zs := by
  induction n generalizing pre l vs zs h s with
  | zero =>
    have e : vs = [] := List.length_eq_zero_iff.mp (by omega)
    subst vs
    exact ⟨s,h,(whileNeq_done (cur.lane.trans cur.nil.symm)).mono (by unfold budget;omega) le_rfl,
      ⟨cur.tape,cur.root,cur.head⟩,st,sp,⟨fun _ _ => rfl,id,by simp⟩⟩
  | succ n ih =>
    cases vs with
    | nil =>
      exact ⟨s,h,(whileNeq_done (cur.lane.trans cur.nil.symm)).mono (by unfold budget;omega) le_rfl,
        ⟨cur.tape,cur.root,cur.head⟩,st,sp,⟨fun _ _ => rfl,id,by simp⟩⟩
    | cons v vs =>
      have lane : s.reg 18 = .ptr v.addr := cur.lane
      have ne : s.reg 18 ≠ s.reg 20 := by simp [lane,cur.nil]
      cases zs with
      | nil =>
        have nil : s.reg 19 = .nil := cur.site
        have branch : (Comparison.equal 19 20).target s = some true := by
          simp [Comparison.target,nil,cur.nil]
        let u := s.put 18 .nil
        have one : tick.Runs s u rate s.size :=
          (Routine.branch_runs (P:=stop.toRoutine 20) (Q:=.seq 20 (test true) nextStep)
            branch (Step.sound stop 20 (s:=s) rfl).1).mono pay.2.2 (max_le le_rfl le_rfl)
        have halt : u.reg 18 = u.reg 20 := cur.nil.symm
        exact ⟨u,h,more ne one ((whileNeq_done halt).mono (by unfold budget;omega) le_rfl),
          ⟨cur.tape,cur.root,cur.head⟩,st,sp,⟨fun _ _ => rfl,id,by simp⟩⟩
      | cons z zs =>
        obtain ⟨y,go,out⟩ := tick_runs live sv st sp cut chain cur
        simp only [List.length_cons] at fuel
        unfold Outcome at out
        split at out
        · rename_i past
          obtain ⟨u,k,run,done_,state,part,res⟩ := ih (l:=l++[z]) cut
            (show spine x = (l++[z]) ++ zs by simpa using chain) st
            (out.2.symm ▸ sp : Split y.heap h f) out.1 (by simp only [List.length_cons];omega)
          exact ⟨_,_,more ne go run,done_,state,part,res.skip sv cut past⟩
        rename_i before
        have mv : v ∈ x.lane d := by simp [cut]
        have mz : z ∈ spine x := by simp [chain]
        obtain ⟨next_,p,pin,off⟩ := mark_ok live st sp mv mz τ c
        rw [←out.2] at p
        obtain ⟨u,k,run,done_,state,part,res⟩ := ih (pre:=pre++[v])
          (show x.lane d = (pre++[v]) ++ vs by simpa using cut) chain next_ p out.1
          (by simp only [List.length_cons];omega)
        exact ⟨_,_,more ne go run,done_,state,part,
          res.visit live sv cut chain (lt_of_not_ge before) pin off⟩

end Pin

end DCH.Unified.Merger.SpineCore.Init
