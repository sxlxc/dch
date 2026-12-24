module
public import DCH.Unified.Merger.DisjointCoreWindow.CursorWrite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace PacketSite

open FingerTree24Mut (Step)
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open DisjointCoreCreate.Payload (Path entry key)
open Cursor (At keys)

variable {s t : ArchivePath.State} {z : SiteData} {h f : Heap}
  {vs : List Loc} {r : ℝ} {p q w : Word}

/-- Retain field 9 while installing the new root, both fingers, and the open flags.
Registers 33 to 36 hold the two opposite cursors and their exclusive stops. -/
def directInstall (side : Bool) : Step 124 10 := .seqList [
  .const (flag side) 2,.write 32 0 24,.write 32 1 25,.write 32 4 0,.write 32 6 2,
  .copy 32 4,.copy 33 2,.copy 34 3,.copy 35 22,.copy 36 23]

theorem directInstall_exec (pos : s.reg 32 = .ptr z.addr)
    (sp : Split s.heap h f) (rd : At h z p q w .nil .nil .nil .nil)
    (nd : (keys z).Nodup) (side : Bool) (vs : List Loc) (ks : List ℝ) (n : ℕ) (a : Heap) :
    let y := opened z side vs ks (s.reg 0) n a
    let g := h.insert z.addr (siteRow y (s.reg 24) (s.reg 25) .nil .nil w)
    ∃ t, (directInstall side).exec s = some t ∧ Split t.heap g f ∧
      At g y (s.reg 24) (s.reg 25) w .nil .nil .nil .nil ∧
      t.reg 4 = .ptr y.addr ∧ t.reg 2 = s.reg 33 ∧ t.reg 3 = s.reg 34 ∧
      t.reg 22 = s.reg 35 ∧ t.reg 23 = s.reg 36 ∧ g.keys = h.keys := by
  intro y g
  have update : Function.update (Function.update (Function.update (Function.update
      (siteRow z p q .nil .nil w) 0 (s.reg 24)) 1 (s.reg 25)) 4 (s.reg 0)) 6
      (.scalar (flag side)) = siteRow y (s.reg 24) (s.reg 25) .nil .nil w := by
    funext i
    fin_cases i <;> try rfl
    cases side <;> norm_num [siteRow,y,opened,SiteData.flags,flag]
  let t : ArchivePath.State := ⟨((((((s.put 2 (.scalar (flag side))).put 4 (s.reg 32)).put 2 (s.reg 33)).put 3
    (s.reg 34)).put 22 (s.reg 35)).put 23 (s.reg 36)).reg,
    s.heap.insert z.addr (siteRow y (s.reg 24) (s.reg 25) .nil .nil w)⟩
  have m := Finmap.mem_of_lookup_eq_some rd.site
  simp [keys] at nd
  refine ⟨t,?_,sp.insert (sp.sep _ m) _,⟨Finmap.lookup_insert _,
    (Finmap.lookup_insert_of_ne _ (Ne.symm nd.1.1)).trans rd.lo,
    (Finmap.lookup_insert_of_ne _ (Ne.symm nd.1.2)).trans rd.hi⟩,?_,rfl,rfl,rfl,rfl,?_⟩
  · simp +decide [directInstall,Step.seqList,Step.exec,Store.put,sp.read rd.site,pos,update,t]
  · exact pos
  simp only [g,keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr m)]

def directFinish (side : Bool) : Step 124 10 := .seq (directInstall side) Cursor.publish

theorem directFinish_exec (pos : s.reg 32 = .ptr z.addr)
    (sp : Split s.heap h f) (rd : At h z p q w .nil .nil .nil .nil)
    (nd : (keys z).Nodup) (side : Bool) (vs : List Loc) (ks : List ℝ) (n : ℕ) (a : Heap) :
    let y := opened z side vs ks (s.reg 0) n a
    ∃ t g, (directFinish side).exec s = some t ∧ Split t.heap g f ∧ g.keys = h.keys ∧
      At g y (s.reg 24) (s.reg 25) w (s.reg 33) (s.reg 34) (s.reg 35) (s.reg 36) ∧
      (∀ i ∉ keys z, g.lookup i = h.lookup i) ∧ t.reg 4 = w := by
  intro y
  obtain ⟨u,ev,part,installed,cur,l,r,b,e,size⟩ := directInstall_exec pos sp rd nd side vs ks n a
  obtain ⟨t,g,go,final,sz,new_,away,_,next⟩ := Cursor.publish_exec part cur installed nd
  rw [l,r,b,e] at new_
  refine ⟨t,g,by rw [directFinish,Step.exec,ev,Option.bind_some,go],
    final,sz.trans size,new_,?_,next⟩
  intro i m
  exact (away _ m).trans (Finmap.lookup_insert_of_ne _ (fun eq => m (by simp [keys,eq])))

end PacketSite

end DCH.Unified.Merger.DisjointCoreWindow
