module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateJobCommit
import Mathlib.Tactic

/-! A list of buffered intervals is processed once. Reconnect the linked patches in reverse order and charge every call to the corresponding interval. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts
open ShortcutGuardScan (Ordered Increasing)
variable {l mid r : List CutGuard} {ms : List Point} {blocks : List Block}

variable {K N : Finset Shortcut} {x : ℝ} {old next : List CutGuard} {g : CutGuard}

open MarkerRead (Row Reads)
variable {edge current : Fields} {links : CutGuard → Links}

variable {j : Job} {p : CutPatch} {js : List Job}

def OrderedJobs (js : List Job) := js.Pairwise (fun i j => i.hi≤j.lo)

def OffJobs (js : List Job) (x : ℝ) := ∀j∈js,x∉Ioo j.lo j.hi

theorem Job.ProtectedBy.later (ok : j.ProtectedBy S T H K E Z old p)
    (same : ∀x∈Icc j.lo j.hi,Agrees T K N x) : j.ProtectedBy S T H N E Z old p := by
  obtain ⟨l,r,o,F,gs,split,w,plan,sub,crop,built,stable⟩ := ok
  exact ⟨l,r,o,F,gs,split,w,plan,sub,crop,built,fun x pos => (stable x pos).trans (same x pos)⟩

structure Repaired (S T : Finset Point) (H N : Finset Shortcut) (E : Finset Point) (Z : Set ℝ)
    (old : List CutGuard) (js : List Job) (v : List CutPatch × Fields) : Prop where
  store : ∃next,Applied old v.1 next ∧ ExtentStore S T N next v.2
  off : ∀x,OffJobs js x → Agrees T H N x
  aligned : List.Forall₂ (fun j p => Job.ProtectedBy S T H N E Z old j p) js v.1

theorem Repaired.each {v : List CutPatch × Fields} (pass : Repaired S T H N E Z old js v) :
    ∀j∈js,∃p∈v.1,j.ProtectedBy S T H N E Z old p := by
  have aux {js : List Job} {ps : List CutPatch}
      (ok : List.Forall₂ (fun j p => Job.ProtectedBy S T H N E Z old j p) js ps) :
      ∀j∈js,∃p∈ps,j.ProtectedBy S T H N E Z old p := by
    induction ok with
    | nil => simp
    | @cons j p js ps h _ ih =>
      intro u m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨p,List.mem_cons_self,h⟩
      obtain ⟨w,mw,link⟩ := ih _ m
      exact ⟨w,List.mem_cons_of_mem _ mw,link⟩
  exact aux pass.aligned

theorem propagate {ps : List CutPatch}
    (aligned : List.Forall₂ (fun j p => Job.ProtectedBy S T H K E Z old j p) js ps)
    (later : ∀u∈js,j.hi≤u.lo) (d : Changes T K N j.lo j.hi) :
    List.Forall₂ (fun j p => Job.ProtectedBy S T H N E Z old j p) js ps := by
  induction aligned with
  | nil => exact .nil
  | @cons u _ _ _ h _ ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp later
    exact .cons (h.later (fun _ pos => d.agree (fun hit => hit.2.not_ge (first.trans pos.1)))) (ih rest)

def visits (chain : List Point) (js : List Job) :=
  (js.map (fun j => j.cost chain + 9)).sum

theorem changes_run (ok : ∀j∈js,j.Valid S T H E Z) (ordered : OrderedJobs js)
    (orig : ExtentStore S T H old edge) (table : JumpTable T old links) :
    let out := changes edge links js
    (∃N,Repaired S T H N E Z old js out.ret) ∧
    out.time≤visits (UpperChain (discretize T H)) js+1 := by
  induction js with
  | nil =>
    simp only [changes,TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,TimeM.time_tick,TimeM.time_pure]
    exact ⟨⟨H,⟨old,.done _,orig⟩,fun _ _ => .refl,.nil⟩,by simp [visits]⟩
  | cons j js ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨earlier,after_⟩ := List.pairwise_cons.mp ordered
    obtain ⟨⟨K,tail⟩,time⟩ := ih rest after_
    obtain ⟨next,ran,store⟩ := tail.store
    have stable (x) (pos : x∈Icc j.lo j.hi) :=
      tail.off x fun u mu hit => hit.1.not_ge (pos.2.trans (earlier _ mu))
    let p := (j.read edge links).ret
    obtain ⟨N,ys,applied,index,d,here⟩ := (first.scanned orig table).commit orig.index store stable
    simp only [changes,TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,TimeM.time_tick,TimeM.time_pure]
    refine ⟨⟨N,⟨ys,.cons ran applied,index⟩,?_,?_⟩,?_⟩
    · intro x off
      exact (tail.off x (fun u mu => off u (.tail _ mu))).trans (d.agree (off j List.mem_cons_self))
    · exact .cons here (propagate tail.aligned earlier d)
    · have billed := first.cost orig table (changes edge links js).ret.2
      simp only [visits,List.map_cons,List.sum_cons] at time ⊢
      omega

end CreateShortcuts

end DCH.Merger
