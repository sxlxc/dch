module
public import DCH.Unified.Merger.DisjointCoreWindow.SidePush
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open FingerTree24Mut (Step)
open Cursor (At keys Published)

def slot (n : ℕ) : Port := ⟨40 + min n 32,by omega⟩

def batch : ℕ → Step 124 10
  | 0 => .skip
  | n+1 => .ifEq (slot (n+1)) 0 .skip
    (.seq (.read (slot (n+1)) 9 (slot n)) (.seq (batch n) (route (slot (n+1)))))

variable {s : State} {h f : Heap} {zs : List SiteData} {table : Bool → Cursor.Ends} {n : ℕ}

theorem batch_exec (sp : Split s.heap h f) (pub : Published table h zs)
    (nd : (zs.flatMap keys).Nodup) (small : zs.length ≤ n) (cap : n ≤ 32)
    (nil : s.reg 0 = .nil) (heads : ∀ d, s.reg (head d) = .nil)
    (cur : s.reg (slot n) = front (zs.map SiteData.addr)) :
    ∃ t g, (batch n).exec s = some t ∧ Split t.heap g f ∧ g.keys = h.keys ∧
      (∀ d, Published table g (side zs d)) ∧
      (∀ j ∉ zs.flatMap keys, g.lookup j = h.lookup j) ∧
      (∀ d, t.reg (head d) = front ((side zs d).map SiteData.addr)) ∧
      ∀ j, 5 ≤ j.val → (j.val < 40 ∨ 40+n ≤ j.val) → t.reg j = s.reg j := by
  induction n generalizing s h zs with
  | zero =>
    obtain rfl : zs = [] := by simpa using small
    exact ⟨s,h,rfl,sp,rfl,fun _ => trivial,fun _ _ => rfl,heads,fun _ _ _ => rfl⟩
  | succ n ih =>
    cases zs with
    | nil =>
      exact ⟨s,h,by simp [batch,Step.exec,cur,nil,front,optPtr],sp,rfl,fun _ => trivial,
        fun _ _ => rfl,heads,fun _ _ _ => rfl⟩
    | cons z zs =>
      obtain ⟨⟨p,q,rd⟩,tail⟩ := pub
      rw [List.flatMap_cons] at nd
      obtain ⟨single,rest,sep⟩ := List.nodup_append.mp nd
      have pos : s.reg (slot (n+1)) = .ptr z.addr := cur
      let u := s.put (slot n) (front (zs.map SiteData.addr))
      have read : (Step.read (slot (n+1)) 9 (slot n)).exec s = some u := by
        simp [Step.exec,pos,sp.read rd.site];rfl
      have keep (j : Port) (off : j.val < 40 ∨ 40+n < j.val) : u.reg j = s.reg j :=
        Function.update_of_ne (show j ≠ slot n by simp [slot,Fin.ext_iff];omega) ..
      obtain ⟨v,k,ev,part,ks,both,away,hd,safe⟩ := ih (s:=u) sp tail rest
        (by simpa using small) (by omega) ((keep 0 (.inl (by decide))).trans nil)
        (fun d => (keep (head d) (.inl (by cases d <;> decide))).trans (heads d))
        (by simp [u,Store.put])
      have big : 5 ≤ (slot (n+1)).val := by simp [slot];omega
      have top : v.reg (slot (n+1)) = .ptr z.addr :=
        (safe _ big (by simp [slot];omega)).trans ((keep _ (by simp [slot];omega)).trans pos)
      obtain ⟨t,g,go,final,sz,placed,same,heads',last⟩ :=
        push_exec part top big (rd.move fun i m => away i (fun e => sep _ m _ e rfl)) single
      refine ⟨t,g,?_,final,sz.trans ks,?_,?_,?_,?_⟩
      · rw [batch,Step.exec,ite_eq_right (by simp [pos,nil]),Step.exec,read,
          Option.bind_some,Step.exec,ev,Option.bind_some,go]
      · intro d
        have done := move (g:=g) (both d) (fun i m =>
          same i (fun e => sep _ (by simp [keys]) _ (subkeys m) e.symm))
        rw [side_cons]
        split
        next eq =>
          subst d
          rw [hd] at placed
          exact ⟨⟨_,_,placed⟩,done⟩
        exact done
      · intro j m
        rw [List.flatMap_cons,List.mem_append,not_or] at m
        exact (same j (fun e => m.1 (by simp [keys,e]))).trans (away j m.2)
      · intro d
        rw [heads',hd,side_cons]
        split <;> rfl
      intro j hj off
      exact (last _ hj).trans ((safe j hj (by omega)).trans (keep j (by omega)))

theorem budget (n : ℕ) : (batch n).cost = 61*n ∧ (batch n).allocs = 0 := by
  have cost (i) : (route i).cost = 57 := by
    simp [route,branch,closedCodes,Cursor.evens,putSite,Step.seqList,Step.cost]
  have space (i) : (route i).allocs = 0 := by
    simp [route,branch,closedCodes,Cursor.evens,putSite,Step.seqList,Step.allocs]
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [batch,Step.cost,Step.allocs,cost,space,ih.1,ih.2]
    omega

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
