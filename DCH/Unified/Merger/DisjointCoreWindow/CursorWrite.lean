module
public import DCH.Unified.Merger.DisjointCoreWindow.CursorRead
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

/-- The stops are exclusive. Store the east stop on the lower boundary
(forward iteration) and the west stop on the upper boundary. -/
def publish : Step 124 10 := .seqList [
  .read 4 2 5,.read 4 3 6,.write 5 3 23,.write 6 3 22,.write 4 7 2,.write 4 8 3,.read 4 9 4]

def keys (z : SiteData) := [z.addr,z.lo.addr,z.hi.addr]

def placed (s : ArchivePath.State) (h : Heap) (z : SiteData) (p q w : Word) :=
  ((h.insert z.lo.addr (boundRow z.lo (s.reg 23))).insert z.hi.addr
    (boundRow z.hi (s.reg 22))).insert z.addr (siteRow z p q (s.reg 2) (s.reg 3) w)

structure At (h : Heap) (z : SiteData) (p q w head tail west east : Word) : Prop where
  site : h.lookup z.addr = some (siteRow z p q head tail w)
  lo : h.lookup z.lo.addr = some (boundRow z.lo east)
  hi : h.lookup z.hi.addr = some (boundRow z.hi west)

def Keep (s t : ArchivePath.State) := ∀ i, i ≠ 4 → i ≠ 5 → i ≠ 6 → t.reg i = s.reg i

variable {s : ArchivePath.State} {h f : Heap} {z : SiteData} {p q w : Word}

theorem publish_exec (sp : Split s.heap h f) (cur : s.reg 4 = .ptr z.addr)
    (rd : At h z p q w .nil .nil .nil .nil) (nd : (keys z).Nodup) :
    ∃ t g, publish.exec s = some t ∧ Split t.heap g f ∧ g.keys = h.keys ∧
      At g z p q w (s.reg 2) (s.reg 3) (s.reg 22) (s.reg 23) ∧
      (∀ i ∉ keys z, g.lookup i = h.lookup i) ∧ Keep s t ∧ t.reg 4 = w := by
  simp [keys] at nd
  obtain ⟨⟨sl,sr⟩,lr⟩ := nd
  have firstUpdate (b : BoundRec) (v : Word) :
      Function.update (boundRow b) 3 v = boundRow b v := by
    funext i;fin_cases i <;> rfl
  have secondUpdate : Function.update (Function.update (siteRow z p q .nil .nil w) 7
      (s.reg 2)) 8 (s.reg 3) = siteRow z p q (s.reg 2) (s.reg 3) w := by
    funext i;fin_cases i <;> rfl
  let t : ArchivePath.State := ⟨(((s.put 5 (.ptr z.lo.addr)).put 6 (.ptr z.hi.addr)).put 4 w).reg,
    placed s s.heap z p q w⟩
  have fields : (siteRow z p q .nil .nil w) 2 = .ptr z.lo.addr ∧
      (siteRow z p q .nil .nil w) 3 = .ptr z.hi.addr ∧ (siteRow z p q (s.reg 2) (s.reg 3) w) 9 = w :=
    ⟨rfl,rfl,rfl⟩
  have ev : publish.exec s = some t := by
    simp +decide [publish,Step.seqList,Step.exec,Store.put,cur,sp.read rd.site,fields.1,
      fields.2.1,fields.2.2,sp.read rd.lo,sp.read rd.hi,Finmap.lookup_insert_of_ne _ (Ne.symm lr),
      Finmap.lookup_insert_of_ne _ sl,Finmap.lookup_insert_of_ne _ sr,firstUpdate,secondUpdate,t,placed]
  have a := Finmap.mem_of_lookup_eq_some rd.lo
  have b := Finmap.mem_of_lookup_eq_some rd.hi
  have c := Finmap.mem_of_lookup_eq_some rd.site
  refine ⟨t,placed s h z p q w,ev,((sp.insert (sp.sep _ a) _).insert (sp.sep _ b) _).insert
    (sp.sep _ c) _,?_,⟨Finmap.lookup_insert _,?_,?_⟩,?_,?_,rfl⟩
  · simp only [placed,keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr a),
      Finset.insert_eq_of_mem (Finmap.mem_keys.mpr b),Finset.insert_eq_of_mem (Finmap.mem_keys.mpr c)]
  · rw [placed,Finmap.lookup_insert_of_ne _ (Ne.symm sl),Finmap.lookup_insert_of_ne _ lr,Finmap.lookup_insert]
  · rw [placed,Finmap.lookup_insert_of_ne _ (Ne.symm sr),Finmap.lookup_insert]
  · intro i m
    simp [keys] at m
    rw [placed,Finmap.lookup_insert_of_ne _ m.1,Finmap.lookup_insert_of_ne _ m.2.2,
      Finmap.lookup_insert_of_ne _ m.2.1]
  intro i x y v;simp [t,Store.put,x,y,v]

end Cursor

end DCH.Unified.Merger.DisjointCoreWindow
