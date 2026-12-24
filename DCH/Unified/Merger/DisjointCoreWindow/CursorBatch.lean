module
public import DCH.Unified.Merger.DisjointCoreWindow.CursorOne
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace Cursor

open FingerTree24Mut (Step)
open WindowQueue (Rows)
variable {s t : ArchivePath.State} {h g f : Heap} {z : SiteData} {zs : List SiteData}
  {p q w a b c d : Word}

def batch : ℕ → Step 124 10
  | 0 => .skip
  | n+1 => .ifEq 4 0 .skip (.seq one (batch n))

theorem batch_exec {n : ℕ} (sp : Split s.heap h f) (nil : s.reg 0 = .nil)
    (cur : s.reg 4 = front (zs.map SiteData.addr)) (rows : Rows h zs)
    (nd : (zs.flatMap keys).Nodup) (small : zs.length ≤ n) :
    ∃ t g, (batch n).exec s = some t ∧ Split t.heap g f ∧ g.keys = h.keys ∧
      Published (ranges s) g zs ∧ (∀ i ∉ zs.flatMap keys, g.lookup i = h.lookup i) ∧
      Stable s t ∧ t.reg 4 = .nil := by
  induction n generalizing s h zs with
  | zero =>
    have eq : zs = [] := by simpa using small
    subst zs
    exact ⟨s,h,rfl,sp,rfl,trivial,fun _ _ => rfl,fun _ _ => rfl,cur⟩
  | succ n ih =>
    cases zs with
    | nil =>
      exact ⟨s,h,by simp [batch,Step.exec,cur,front,nil,optPtr],sp,rfl,trivial,
        fun _ _ => rfl,fun _ _ => rfl,cur⟩
    | cons z zs =>
      obtain ⟨⟨p,q,site,lo,hi⟩,tail⟩ := rows
      rw [List.flatMap_cons] at nd
      obtain ⟨single,rest,sep⟩ := List.nodup_append.mp nd
      have pos : s.reg 4 = .ptr z.addr := cur
      have old : At h z p q (front (zs.map SiteData.addr)) .nil .nil .nil .nil := ⟨site,lo,hi⟩
      obtain ⟨v,k,ev,part,size,⟨l,r,rd⟩,away,stable,next⟩ := one_exec sp pos old single
      have after := moveRows (g:=k) tail fun i m => away i (fun e => sep i e i m rfl)
      obtain ⟨t,g,go,final,sz,pub,same,safe,last⟩ := ih part
        ((stable 0 (by decide)).trans nil) next after rest (by simpa using small)
      rw [stable.ranges_eq] at pub
      refine ⟨t,g,?_,final,sz.trans size,⟨⟨l,r,rd.move fun i m => same i
        (fun e => sep i m i e rfl)⟩,pub⟩,?_,stable.trans safe,last⟩
      · rw [batch,Step.exec,ite_eq_right (by simp [pos,nil]),
          Step.exec,ev,Option.bind_some,go]
      intro i m
      rw [List.flatMap_cons,List.mem_append,not_or] at m
      exact (same i m.2).trans (away i m.1)

theorem subkeys (zs : List SiteData) : (zs.flatMap keys).Sublist (zs.flatMap SiteData.ids) := by
  induction zs with
  | nil => exact .slnil
  | cons z zs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    refine List.Sublist.append ?_ ih
    simp only [SiteData.ids,List.append_assoc]
    exact List.sublist_append_left _ _

theorem queue_unique {r : ℕ} {x : Data} {v : Store R_win 10}
    (graph : Graph x r h) (perm : zs.Perm (queueSites x v)) :
    (zs.flatMap keys).Nodup := by
  have nd := (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.1
  have all := nd.sublist (subkeys x.both)
  rw [(perm.flatMap_right keys).nodup_iff,queueSites,List.flatMap_map]
  exact all.sublist (List.filter_sublist.flatMap keys)

end Cursor

end DCH.Unified.Merger.DisjointCoreWindow
