module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningTree
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.Opening
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

variable {s t : ArchivePath.State} {z : SiteData} {w : Word} {a f : Heap}

def vacant : Step 124 10 := .seq (.clear 24) (.clear 25)

theorem empty_tree (ptr : s.reg 0 = z.handle) (nil : z.handle = .nil)
    (es : z.entries = []) (phi : z.splitterPhi = 0) (st : z.storage = ∅) :
    ∃ u, (vacant.toRoutine 8).Runs s u 3 s.size ∧ Restored s u z ∅ 0 4 ∅ := by
  let u := (s.put 24 .nil).put 25 .nil
  have ev : vacant.exec s = some u := rfl
  refine ⟨u,(Step.sound _ _ ev).1,?_,by simp [st],by simp,by simp [u,Store.put],
    fun _ _ => rfl,by simp [CertRefine.Seed.Contains],.inl ⟨ptr.trans nil,rfl,rfl,es,rfl,rfl⟩,
    ?_,by omega⟩
  · intro i hi
    simp [u,Store.put,show i ≠ 24 by omega,show i ≠ 25 by omega]
  rw [es,fastSplitter.openPhi_nil,phi]
  ring

theorem released (single : Suspended z false) (rel : Released z s t a f false) (sp : Split s.heap z.storage f) :
    ∃ n m, Restored s t z a n m (removed z) := by
  obtain ⟨n,m,rep,le,fee⟩ := rel.single
  obtain ⟨i,eq,off,erased⟩ := rel.freed
  have mem : i ∈ z.storage := by
    obtain ⟨_,_,_,⟨j,ptr,_,h⟩,_⟩ := single
    cases Word.ptr.inj (eq.symm.trans ptr)
    rw [h];simp
  have dom : a.keys = z.storage.keys \ {i} := by
    have e : t.heap.keys = s.heap.keys \ {i} := by rw [←erased,Finmap.keys_erase];ext;simp;tauto
    rw [rel.split.eq,sp.eq,Finmap.keys_union,Finmap.keys_union] at e
    ext j
    by_cases m : j ∈ f
    · simp [show j ∉ a.keys from fun h => rel.split.sep _ (Finmap.mem_keys.mp h) m,
        show j ∉ z.storage.keys from fun h => sp.sep _ (Finmap.mem_keys.mp h) m]
    simpa [show j ∉ f.keys by rwa [Finmap.mem_keys]] using Finset.ext_iff.mp e j
  rw [removed,eq]
  refine ⟨n,m,rel.keep,dom,?_,?_,?_,fun _ _ lk => rel.split.read lk,rep,fee,le⟩
  · intro j hj;rw [Finset.mem_singleton] at hj;subst j;exact ⟨eq,mem⟩
  · rw [←erased,Finmap.keys_erase];ext;simp;tauto
  intro j hj;rw [←erased,Finmap.lookup_erase_ne (by simpa using hj)]

def retain : Step 124 10 := .seq (.seqList [.copy 32 4,.copy 33 2,.copy 34 3,
  .copy 35 22,.copy 36 23]) Cursor.publish

theorem retain_runs (input : Ready s.heap z w) (pos : s.reg 32 = .ptr z.addr)
    (joined : Retained z) :
    ∃ t, (retain.toRoutine 8).Runs s t 23 s.size ∧ Done s t z z w 0 ∅ := by
  obtain ⟨p,q,rd⟩ := input.rows
  let u := ((((s.put 4 (s.reg 32)).put 2 (s.reg 33)).put 3 (s.reg 34)).put 22
    (s.reg 35)).put 23 (s.reg 36)
  obtain ⟨t,g,ev,part,eq,rows,away,stable,next⟩ :=
    Cursor.publish_exec (s:=u) (whole s.heap) pos rd input.unique
  have go : retain.exec s = some t := ev
  have same : t.heap = g := part.eq.trans Finmap.union_empty
  refine ⟨t,(Step.sound _ _ go).1,?_,next,⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,
    fun _ => joined,fun _ => rfl,by simp,by simp,by simp,by simp [surcharge],by omega⟩,
    ⟨⟨p,q,same.symm ▸ rows,by rw [Represents,ite_eq_left input.closed];exact joined⟩,?_⟩,
    ⟨by rw [same,eq,Finset.sdiff_empty],?_,by simp,?_⟩⟩
  · intro i hi
    rw [stable i (by omega) (by omega) (by omega)]
    simp [u,Store.put,show i ≠ 4 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega,
      show i ≠ 22 by omega,show i ≠ 23 by omega]
  · intro i r lk
    exact part.read ((away _ (fun m => input.off _ m (Finmap.mem_keys.mpr
      (Finmap.mem_of_lookup_eq_some lk)))).trans (input.stored _ _ lk))
  · intro i m
    rw [same];exact away _ fun k => m (by simpa using key_id k)
  intro i m _
  rw [same];exact away _ (by simpa using m)

end DCH.Unified.Merger.DisjointCoreWindow.Opening
