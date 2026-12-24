module
public import DCH.Unified.Merger.SpineFront.DeletePins
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open FingerTree24Mut (Step)
open Extract

def pinDeletion : Step 140 10 :=
  .seq (.read 126 2 2) (.seq (.read 127 2 3) repoint)

def slabAndPinDeletion : Routine 140 10 :=
  .seq 19 spineSlabRoutine (pinDeletion.toRoutine 0)

variable {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b : Bool}
  {p : Point} {h f owned ext : Heap} {s : Machine} {D : Directory} {pkt : Word}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}

theorem pinDeletion_runs
    (post : PostSlab root I J K G u b false p [] h f (low s) owned ext x a lo hi rows l r)
    (cand : Candidates (bank s) x lo a.pivot hi pkt) :
    ∃ t, (pinDeletion.toRoutine 0).Runs s t 26 s.size ∧
      Split t.heap owned (retarget ext lo a.pivot hi lo.cache hi.cache ∪ f) ∧
      (retarget ext lo a.pivot hi lo.cache hi.cache).Disjoint f ∧
      Saved (low t) h root l (ids rows) r ∧ t.reg 1 = front (ids rows) ∧ bank t = bank s := by
  obtain ⟨pre,tail,span⟩ := post.near.span
  have ml : lo ∈ x.lane b := by simp [span]
  have mh : hi ∈ x.lane b := by simp [span]
  obtain ⟨_,ll,cl⟩ := (post.cache (inAll ml)).1
  obtain ⟨_,lh,ch⟩ := (post.cache (inAll mh)).1
  obtain ⟨part,dis⟩ := post.split.swap post.disjoint
  change Split s.heap ext (owned ∪ f) at part
  let y := (s.put 2 (.ptr lo.cache)).put 3 (.ptr hi.cache)
  have keep (i : Fin 140) (m : 5 ≤ i.val) : y.reg i = s.reg i := by
    simp [y,Store.put,show i ≠ 2 by omega,show i ≠ 3 by omega]
  have bankEq : bank y = bank s := funext fun i => keep (Fin.natAdd 124 i) (by simp;omega)
  have mem {v : Loc} (mv : v ∈ x.lane b) (i) (hit : i ∈ v.shortcut) : i ∈ ext := by
    obtain ⟨_,rd,_⟩ := post.cut_access mv hit
    exact Finmap.mem_of_lookup_eq_some rd
  obtain ⟨t,ev,sp,save⟩ := repoint_exec (s:=y) (w:=lo.cache) (e:=hi.cache)
    part (bankEq.symm ▸ cand) rfl rfl
    (fun i m => mem ml i (guardTarget_eq_some.mp m).2)
    (fun i m => mem mh i (guardTarget_eq_some.mp m).2)
  have go : pinDeletion.exec s = some t := by
    have lptr : s.reg 126 = .ptr lo.addr := cand.before
    have hptr : s.reg 127 = .ptr hi.addr := cand.after
    simp +decide [pinDeletion,Step.exec,lptr,hptr,part.read ll,part.read lh,cl,ch,Store.put]
    exact ev
  have run := (Step.sound _ 0 go).1
  rw [show pinDeletion.allocs = 0 by decide,Nat.add_zero] at run
  have same (i : Fin 140) (m : 5 ≤ i.val) := (save i (by omega)).trans (keep i m)
  exact ⟨t,run.mono (by decide) le_rfl,(sp.swap dis).1,(sp.swap dis).2,
    post.saved.keep (fun i m => same (Fin.castAdd 16 i) m),
    (save 1 (by decide)).trans post.head,funext fun i => same (Fin.natAdd 124 i) (by simp;omega)⟩

end DCH.Unified.Merger.SpineFront
