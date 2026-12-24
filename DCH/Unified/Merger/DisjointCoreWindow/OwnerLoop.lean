module
public import DCH.Unified.Merger.DisjointCoreWindow.OwnerWrite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open TaggedLane
open FingerTree24Mut (Step)

variable {h : Heap} {s : State} {pre vs : List Loc} {owner : TaggedPoint → Word}

theorem commitLoop_runs (nd : (vs.flatMap pair).Nodup)
    (rows : Pending h s.heap owner pre vs)
    (start : s.reg 3 = after vs) (nil : s.reg 0 = .nil) (p : s.reg 2 = before pre) :
    ∃ t, commitLoop.Runs s t (13*vs.length + 1) s.size ∧ t.heap.keys = s.heap.keys ∧
      (∀ v ∈ vs, t.heap.lookup v.node = h.lookup v.node ∧
        ∃ row, h.lookup v.addr = some row ∧
          t.heap.lookup v.addr = some (Function.update row 7 (owner v.point))) ∧
      (∀ i ∉ vs.flatMap pair, t.heap.lookup i = s.heap.lookup i) ∧
      ∀ i, i = 0 ∨ i = 4 ∨ 7 ≤ i.val → t.reg i = s.reg i := by
  induction vs generalizing s pre with
  | nil =>
    exact ⟨s,(whileNeq_done (start.trans nil.symm)).mono (by simp) le_rfl,rfl,by simp,
      fun _ _ => rfl,fun _ _ => rfl⟩
  | cons v vs ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨one,tail,sep⟩ := List.nodup_append.mp nd
    have ne : v.node ≠ v.addr := by simpa [pair] using one
    have pos : s.reg 3 = .ptr v.node := start
    obtain ⟨node,loc,rn,bk,nxt,tag,rl,rd,lk⟩ := rows [] v vs rfl
    rw [List.append_nil] at bk
    obtain ⟨y,step,hp,ks,prev,cur,save⟩ := transfer_runs pos rd lk tag (bk.trans p.symm) ne
    have away (i) (off : i ∉ pair v) : y.heap.lookup i = s.heap.lookup i := by
      simp [pair] at off
      rw [hp,Finmap.lookup_insert_of_ne _ off.1,Finmap.lookup_insert_of_ne _ off.2]
    have sub (i) (m : i ∈ vs.flatMap pair) : y.heap.lookup i = s.heap.lookup i :=
      away _ fun e => sep _ e _ m rfl
    have more : Pending h y.heap owner (pre ++ [v]) vs := by
      intro l w r e
      have m : w ∈ vs := by simp [e]
      obtain ⟨a,b,c,d,f,g,j,k,n⟩ := rows (v::l) w r (by rw [e];rfl)
      exact ⟨a,b,c,by simpa using d,f,g,j,(sub _ (List.mem_flatMap.mpr
        ⟨w,m,by simp [pair]⟩)).trans k,(sub _ (List.mem_flatMap.mpr ⟨w,m,by simp [pair]⟩)).trans n⟩
    obtain ⟨t,run,keys,each,off,keep⟩ := ih tail more (cur.trans nxt)
      ((save 0 (by decide)).trans nil) (by simp [prev,before,optPtr])
    have sz : y.size = s.size := congrArg Finset.card ks
    have diff : s.reg 3 ≠ s.reg 0 := by simp [pos,nil]
    refine ⟨t,(whileNeq_step diff step run).mono (by simp;omega) (by simp [sz]),
      keys.trans ks,?_,?_,fun i m => (keep i m).trans (save i m)⟩
    · intro w m
      rcases List.mem_cons.mp m with rfl|hit
      · have frozen (i) (mi : i ∈ pair w) := off i fun e => sep _ mi _ e rfl
        refine ⟨?_,loc,rl,?_⟩
        · rw [frozen _ (by simp [pair]),hp,Finmap.lookup_insert,rn]
        rw [frozen _ (by simp [pair]),hp,Finmap.lookup_insert_of_ne _ ne.symm,Finmap.lookup_insert]
      exact each w hit
    intro i m
    rw [List.flatMap_cons,List.mem_append,not_or] at m
    exact (off _ m.2).trans (away _ m.1)

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
