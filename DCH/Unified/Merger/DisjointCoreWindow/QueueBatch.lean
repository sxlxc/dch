module
public import DCH.Unified.Merger.DisjointCoreWindow.CenterRelease
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
open FingerTree24Mut (Step)
namespace WindowQueue

def push (j : Port) : Step 124 10 := .seq (.write j 9 1) (.copy j 1)
def uniquePush (j : Port) : List Port → Step 124 10
  | [] => .ifEq j 0 .skip (push j)
  | k::ks => .ifEq j k .skip (uniquePush j ks)
def build : List Port → Step 124 10
  | [] => .seq (.clear 0) (.clear 1)
  | j::js => .seq (build js) (uniquePush j js)

structure Linked (h g : Heap) (xs : List ℕ) : Prop where
  chain : Walk g 9 xs
  nd : xs.Nodup
  keys : g.keys = h.keys
  away : ∀ i ∉ xs, g.lookup i = h.lookup i
  rows : ∀ i ∈ xs, ∀ row, h.lookup i = some row →
    ∃ next, g.lookup i = some (Function.update row 9 next)

variable {s : ArchivePath.State} {h g f : Heap} {xs : List ℕ} {js : List Port}

theorem test (nil : s.reg 0 = .nil) (j : Port) (js : List Port) :
    (uniquePush j js).exec s =
      if s.reg j = .nil ∨ s.reg j ∈ js.map s.reg then some s else (push j).exec s := by
  induction js with
  | nil => simp [uniquePush,Step.exec,nil]
  | cons i is ih =>
    rw [uniquePush,Step.exec,ih,List.map_cons];simp only [List.mem_cons]
    split_ifs <;> first | rfl | tauto

theorem Linked.step (log : Linked h g xs) {i : ℕ} (off : i ∉ xs) (m : i ∈ h) :
    Linked h (updField g (some i) 9 (front xs)) (i::xs) := by
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp m
  have rd := (log.away i off).trans lk
  have hd := updField_lookup_self 9 (front xs) rd
  refine ⟨⟨⟨_,hd,Function.update_self ..⟩,log.chain.update _ (.inr ?_)⟩,
    List.nodup_cons.mpr ⟨off,log.nd⟩,by rw [updField_keys,log.keys],?_,?_⟩
  · exact fun j mj eq => off (Option.some.inj eq ▸ mj)
  · intro j mj
    simp only [List.mem_cons,not_or] at mj
    exact (updField_lookup_ne _ _ (mt Option.some.inj (Ne.symm mj.1))).trans (log.away _ mj.2)
  intro j mj r hit
  rcases List.mem_cons.mp mj with rfl|old
  · obtain rfl := Option.some.inj (lk.symm.trans hit)
    exact ⟨_,hd⟩
  obtain ⟨q,read⟩ := log.rows j old _ hit
  exact ⟨q,(updField_lookup_ne _ _ (mt Option.some.inj (fun e : i = j => off (e ▸ old)))).trans read⟩

theorem build_exec (part : Split s.heap h f)
    (safe : ∀ j ∈ js, 5 ≤ j.val)
    (valid : ∀ j ∈ js, s.reg j = .nil ∨ ∃ i ∈ h, s.reg j = .ptr i) :
    ∃ t g xs, (build js).exec s = some t ∧ Split t.heap g f ∧ Linked h g xs ∧
      (∀ i, i ∈ xs ↔ Word.ptr i ∈ js.map s.reg) ∧
      t.reg 0 = .nil ∧ t.reg 1 = front xs ∧ keep s t := by
  induction js with
  | nil =>
    refine ⟨(s.put 0 .nil).put 1 .nil,h,[],rfl,part,⟨trivial,by simp,rfl,
      fun _ _ => rfl,by simp⟩,by simp,rfl,rfl,?_⟩
    intro j hj
    simp [Store.put,show j ≠ 1 by omega,show j ≠ 0 by omega]
  | cons j js ih =>
    obtain ⟨w,k,ys,ev,sp,log,mem,nil,head,save⟩ :=
      ih (fun i m => safe i (.tail _ m)) (fun i m => valid i (.tail _ m))
    have high := safe j List.mem_cons_self
    have eq : js.map w.reg = js.map s.reg := List.map_congr_left fun i m => save i (safe i (.tail _ m))
    rw [build,Step.exec,ev,Option.bind_some,test nil,save j high,eq,List.map_cons]
    split
    next old =>
      refine ⟨w,k,ys,rfl,sp,log,fun i => ?_,nil,head,save⟩
      rw [mem,List.mem_cons]
      rcases old with e|m
      · simp [e]
      exact ⟨.inr,fun p => p.elim (fun e => e.symm ▸ m) id⟩
    next fresh =>
      obtain ⟨i,m,hit⟩ := (valid j List.mem_cons_self).resolve_left (not_or.mp fresh).1
      have off : i ∉ ys := fun e => (not_or.mp fresh).2 (hit ▸ (mem i).mp e)
      have mk : i ∈ k := by rw [← Finmap.mem_keys,log.keys,Finmap.mem_keys];exact m
      obtain ⟨row,lk⟩ := Finmap.mem_iff.mp mk
      let v := {w with heap := updField w.heap (some i) 9 (front ys)}
      refine ⟨v.put 1 (.ptr i),_,i::ys,?_,sp.poke (n:=some i) (by rintro _ ⟨⟩;exact mk) 9 (front ys),
        log.step off m,by simp [mem,hit],nil,rfl,?_⟩
      · simp [push,Step.exec,save j high,hit,sp.read lk,head,v,updField,Store.put]
      intro n hn
      simp [v,Store.put,show n ≠ 1 by omega,save n hn]

end WindowQueue

end DCH.Unified.Merger.DisjointCoreWindow
