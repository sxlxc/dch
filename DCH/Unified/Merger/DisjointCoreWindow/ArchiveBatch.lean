module
public import DCH.Unified.Merger.DisjointCoreWindow.ArchiveStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

namespace ArchivePath

def prune (a : Lists) (ws : List Word) : Lists :=
  fun b => (a b).filter fun i => decide (Word.ptr i ∉ ws)

def unseen (j : Port) : List Port → Step 124 10
  | [] => .ifEq j 0 .skip (unlink j)
  | k::ks => .ifEq j k .skip (unseen j ks)

def batch : List Port → Step 124 10
  | [] => .skip
  | j::js => .seq (batch js) (unseen j js)

inductive Trail (g : Heap) (a : Lists) : Heap → Lists → Prop
  | start : Trail g a g a
  | cut {h b i p q} (prev : Trail g a h b) (m : i ∈ both b) (rm : Removed h b i p q) :
      Trail g a (excise h p q) (delete b i)

variable {s t : State} {h g f : Heap} {a b : Lists} {js : List Port}

theorem unseen_exec (s : State) (nil : s.reg 0 = .nil) (j : Port) (js : List Port) :
    (unseen j js).exec s =
      if s.reg j = .nil ∨ s.reg j ∈ js.map s.reg then some s else (unlink j).exec s := by
  induction js with
  | nil => simp [unseen,Step.exec,nil]
  | cons i is ih =>
    rw [unseen,Step.exec,ih,List.map_cons];simp only [List.mem_cons]
    split_ifs <;> first | rfl | tauto

theorem Trail.keys (log : Trail g a h b) : h.keys = g.keys := by
  induction log with
  | start => rfl
  | cut _ _ _ ih => simpa [excise] using ih

theorem Trail.chains (log : Trail g a h b) (c : Chains g a) : Chains h b := by
  cases log with
  | start => exact c
  | cut _ _ rm => exact rm.result

theorem prune_cons (a : Lists) (ws : List Word) (i : ℕ) :
    prune a (.ptr i::ws) = delete (prune a ws) i := by
  funext b
  simp [prune,delete,List.filter_filter]

theorem prune_skip (a : Lists) (ws : List Word) (w : Word) (e : w = .nil ∨ w ∈ ws) :
    prune a (w::ws) = prune a ws := by
  funext b
  apply List.filter_congr
  intro i _
  have iff : Word.ptr i ∈ w::ws ↔ Word.ptr i ∈ ws := by
    rw [List.mem_cons];rcases e with rfl|hit
    · simp
    exact ⟨fun h => h.elim (fun eq => eq.symm ▸ hit) id,.inr⟩
  simp only [iff]

theorem batch_exec (c : Chains h a) (sp : Split s.heap h f) (top : heads s a)
    (safe : ∀ j ∈ js, 5 ≤ j.val)
    (input : ∀ j ∈ js, s.reg j = .nil ∨ ∃ i ∈ both a, s.reg j = .ptr i) :
    ∃ t g, (batch js).exec s = some t ∧ Split t.heap g f ∧
      Trail h a g (prune a (js.map s.reg)) ∧ heads t (prune a (js.map s.reg)) ∧ keep s t := by
  induction js with
  | nil =>
    have eq : prune a [] = a := by funext b;simp [prune]
    rw [List.map_nil,eq];exact ⟨s,h,rfl,sp,.start,top,fun _ _ => rfl⟩
  | cons j js ih =>
    obtain ⟨w,k,ev,part,log,hd,save⟩ := ih (fun _ m => safe _ (.tail _ m))
      (fun _ m => input _ (.tail _ m))
    have high := safe _ List.mem_cons_self
    have eq : js.map w.reg = js.map s.reg :=
      List.map_congr_left fun n m => save _ (safe _ (.tail _ m))
    rw [batch,Step.exec,ev,Option.bind_some,unseen_exec w hd.1,save j high,eq,List.map_cons]
    split
    next old => rw [prune_skip _ _ _ old];exact ⟨w,k,rfl,part,log,hd,save⟩
    next fresh =>
      obtain ⟨i,m,hit⟩ := (input _ List.mem_cons_self).resolve_left (not_or.mp fresh).1
      have mem : i ∈ both (prune a (js.map s.reg)) := by
        obtain ⟨d,n⟩ := member_iff.mp m
        exact member_iff.mpr ⟨d,List.mem_filter.mpr ⟨n,decide_eq_true (by rw [← hit];exact (not_or.mp fresh).2)⟩⟩
      obtain ⟨p,q,rm⟩ := (log.chains c).remove mem
      obtain ⟨t,run,out,top',same⟩ := unlink_exec ((save j high).trans hit) high part (log.chains c) hd rm
      rw [hit,prune_cons]
      exact ⟨t,_,run,out,.cut log mem rm,top',fun k m => (same k m).trans (save k m)⟩

end ArchivePath

end DCH.Unified.Merger.DisjointCoreWindow
