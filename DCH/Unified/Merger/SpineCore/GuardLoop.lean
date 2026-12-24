module
public import DCH.Unified.Merger.SpineCore.GuardTick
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

def loop (mid d : Bool) := repeatWhileNeq 16 19 19 (tick mid d)
def budget (mid d : Bool) (n : ℕ) := (rate mid d + 2) * n + 5

theorem proceed (ne : s.reg 16 ≠ s.reg 19) {y : State}
    (go : (tick mid d).Runs s y (rate mid d) s.size)
    (rest : (loop mid d).Runs y t (budget mid d n) y.size) :
    (loop mid d).Runs s t (budget mid d (n+1)) s.size := by
  apply (whileNeq_step ne go rest).mono
  · rw [budget,budget,Nat.mul_succ];omega
  have := go.output_size
  omega

theorem loop_runs (wld : World x τ A h) (sp : Split s.heap h f)
    (mv : v ∈ x.lane b) (input : Cursor s v save cur)
    (path : Trace x τ A b mid d (v.eval τ) n cur w) :
    ∃ t, (loop mid d).Runs s t (budget mid d n) s.size ∧
      t.heap = s.heap ∧ keep t = save ∧ t.reg 20 = w := by
  induction path generalizing s with
  | done cut test =>
    obtain ⟨t,go,eq,out⟩ := tick_runs wld sp mv cut input test
    obtain ⟨done_,ans⟩ := (show Cursor t v save .nil ∧ _ from out)
    have ne : s.reg 16 ≠ s.reg 19 := by simp [input.site,input.nil]
    exact ⟨t,proceed ne go ((whileNeq_done (done_.site.trans done_.nil.symm)).mono
      (by unfold budget;omega) le_rfl),eq,done_.fields,ans⟩
  | step cut test _ ih =>
    obtain ⟨t,go,eq,out⟩ := tick_runs wld sp mv cut input test
    obtain ⟨u,rest,hp,fields,ans⟩ := ih (eq.symm ▸ sp : Split t.heap h f) out
    have ne : s.reg 16 ≠ s.reg 19 := by simp [input.site,input.nil]
    exact ⟨u,proceed ne go rest,hp.trans eq,fields,ans⟩

def setup : Op := .seqList [.copy 1 21,.copy 3 22,.copy 12 16,.copy 2 17,.clear 19]
def rewind : Op := .seqList [.copy 20 23,.copy 20 16,.copy 21 17,.clear 19]
def restart : Op := .seqList [.copy 20 24,.copy 23 16,.copy 22 17,.clear 19]
def publish : Op := .seq (.copy 24 5) (.copy 20 6)

def search : Prog := .seq 19 (setup.toRoutine 19) (.seq 19 (loop true true)
  (.seq 19 (rewind.toRoutine 19) (.seq 19 (loop false false)
  (.seq 19 (restart.toRoutine 19) (.seq 19 (loop false true) (publish.toRoutine 19))))))

def price := 16 + 1 + (budget true true 12 + 1 + (16 + 1 + (budget false false 25 + 1 +
  (16 + 1 + (budget false true 25 + 1 + 3)))))

end Seek

end DCH.Unified.Merger.SpineCore
