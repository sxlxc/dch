module
public import DCH.Unified.Merger.SpineFront.Payload
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath
open FingerTree24Mut (Step)
open WindowQueue (Rows)
variable {s : State} {h f : Heap} {j : Port} {z : SiteData} {zs : List SiteData}

/-- Only detached headers lose their two former spine links. -/
def pushRow (j : Port) : Step 124 10 :=
  .seqList [.write j 7 0,.write j 8 0,.write j 9 1,.copy j 1]

def thread : List Port → Step 124 10
  | [] => .seq (.clear 0) (.clear 1)
  | j::js => .seq (thread js) (.ifEq j 0 .skip (pushRow j))

theorem pushRow_exec (sp : Split s.heap h f) (d : Descriptor h z)
    (cur : s.reg j = .ptr z.addr) (nil : s.reg 0 = .nil) :
    ∃ t g, (pushRow j).exec s = some t ∧ Split t.heap g f ∧ g.keys = h.keys ∧
      (∃ p q, g.lookup z.addr = some (siteRow z p q .nil .nil (s.reg 1))) ∧
      (∀ i, i ≠ z.addr → g.lookup i = h.lookup i) ∧ t.reg 0 = .nil ∧
      t.reg 1 = .ptr z.addr ∧ keep s t := by
  obtain ⟨row,rd,fields⟩ := d
  let new := siteRow z (row 0) (row 1) .nil .nil (s.reg 1)
  have write : Function.update (Function.update (Function.update row 7 Word.nil) 8 Word.nil)
      9 (s.reg 1) = new := by
    funext i
    fin_cases i <;> simp +decide [new,siteRow]
    · exact fields 2 (by decide) (by decide)
    · exact fields 3 (by decide) (by decide)
    · exact fields 4 (by decide) (by decide)
    · exact fields 5 (by decide) (by decide)
    exact fields 6 (by decide) (by decide)
  let t := {s.put 1 (.ptr z.addr) with heap := s.heap.insert z.addr new}
  have mem := Finmap.mem_of_lookup_eq_some rd
  refine ⟨t,_,?_,sp.insert (sp.sep _ mem) new,?_,⟨_,_,Finmap.lookup_insert _⟩,
    fun _ ne => Finmap.lookup_insert_of_ne _ ne,nil,rfl,?_⟩
  · simp [pushRow,Step.seqList,Step.exec,cur,nil,sp.read rd,Finmap.insert_insert,write,t];rfl
  · rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr mem)]
  intro k hk
  exact Function.update_of_ne (show k ≠ 1 by omega) ..

def Available (h : Heap) (z : SiteData) :=
  Descriptor h z ∧ h.lookup z.lo.addr = some (boundRow z.lo) ∧
    h.lookup z.hi.addr = some (boundRow z.hi)

theorem thread_exec {js : List Port} (sp : Split s.heap h f)
    (safe : ∀ j ∈ js, 5 ≤ j.val)
    (load : js.map s.reg = (zs.map SiteData.addr).map Word.ptr ++
      List.replicate (js.length - zs.length) .nil)
    (nd : (zs.flatMap Cursor.keys).Nodup) (ready : ∀ z ∈ zs, Available h z) :
    ∃ t g, (thread js).exec s = some t ∧ Split t.heap g f ∧ g.keys = h.keys ∧
      Rows g zs ∧ (∀ i ∉ zs.map SiteData.addr, g.lookup i = h.lookup i) ∧
      t.reg 0 = .nil ∧ t.reg 1 = front (zs.map SiteData.addr) ∧ keep s t := by
  induction js generalizing zs with
  | nil =>
    cases zs with
    | cons => simp at load
    | nil =>
      refine ⟨_,_,rfl,sp,rfl,by constructor,fun _ _ => rfl,rfl,rfl,?_⟩
      intro k hk
      simp [Store.put,show k ≠ 0 by omega,show k ≠ 1 by omega]
  | cons j js ih =>
    have high := safe j List.mem_cons_self
    have tail := fun k (m : k ∈ js) => safe k (.tail _ m)
    cases zs with
    | nil =>
      simp [List.replicate_succ] at load
      obtain ⟨u,g,ev,part,log⟩ := ih tail (by simpa using load.2) nd ready
      obtain ⟨keys,rows,away,nil,head,save⟩ := log
      exact ⟨u,g,by simp [thread,Step.exec,ev,save j high,load.1,nil],part,keys,rows,away,nil,head,save⟩
    | cons z zs =>
      simp only [List.map_cons,List.cons_append,List.length_cons,Nat.succ_sub_succ_eq_sub,
        List.cons.injEq] at load
      obtain ⟨dup,uniq,sep⟩ := List.nodup_append.mp nd
      obtain ⟨u,g,ev,part,keys,rows,away,nil,head,save⟩ :=
        ih tail load.2 uniq (fun y m => ready y (.tail _ m))
      have fix (i) (m : i ∈ Cursor.keys z) : g.lookup i = h.lookup i := by
        apply away
        intro hit
        obtain ⟨y,my,rfl⟩ := List.mem_map.mp hit
        exact sep _ m _ (List.mem_flatMap.mpr ⟨y,my,by simp [Cursor.keys]⟩) rfl
      obtain ⟨⟨row,rd,fields⟩,lo,hi⟩ := ready _ List.mem_cons_self
      have atZ : Descriptor g z := ⟨row,(fix _ (by simp [Cursor.keys])).trans rd,fields⟩
      obtain ⟨v,k,go,out,dom,⟨p,q,lk⟩,other,zero,ptr,keep⟩ :=
        pushRow_exec part atZ ((save j high).trans load.1) nil
      refine ⟨v,k,?_,out,dom.trans keys,⟨⟨p,q,head ▸ lk,?_,?_⟩,?_⟩,?_,zero,ptr,
        fun i m => (keep i m).trans (save i m)⟩
      · simp [thread,Step.exec,ev,save j high,load.1,nil,go]
      · simp [Cursor.keys] at dup
        exact (other _ (Ne.symm dup.1.1)).trans ((fix _ (by simp [Cursor.keys])).trans lo)
      · simp [Cursor.keys] at dup
        exact (other _ (Ne.symm dup.1.2)).trans ((fix _ (by simp [Cursor.keys])).trans hi)
      · exact Cursor.moveRows rows fun i m => other _ (sep _ (by simp [Cursor.keys]) i m).symm
      intro i m
      simp only [List.map_cons,List.mem_cons,not_or] at m
      exact (other i m.1).trans (away i m.2)

end DCH.Unified.Merger.SpineFront
