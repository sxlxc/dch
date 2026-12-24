module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningFrame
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

variable {s u : ArchivePath.State} {z : SiteData} {w : Word} {a h : Heap}
  {gone : Finset ℕ} {n m : ℕ}

theorem whole (h : Heap) : Split h h ∅ :=
  ⟨Finmap.union_empty.symm,fun _ _ => Finmap.notMem_empty⟩

theorem key_id {i : ℕ} (hit : i ∈ keys z) : i ∈ z.ids :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ hit)))

theorem storage_id {i : ℕ} (hit : i ∈ z.storage) : i ∈ z.ids :=
  List.mem_append_right _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr hit))

structure Restored (s u : ArchivePath.State) (z : SiteData) (a : Heap) (n m : ℕ)
    (gone : Finset ℕ) : Prop where
  keep : ∀ i : Fin 124, 32 ≤ i.val → u.reg i = s.reg i
  keys : a.keys = z.storage.keys \ gone
  gone_at : ∀ i ∈ gone, z.handle = .ptr i ∧ i ∈ z.storage
  heap : u.heap.keys = s.heap.keys \ gone
  same : ∀ i ∉ gone, u.heap.lookup i = s.heap.lookup i
  stored : CertRefine.Seed.Contains a u.heap
  tree : Rep (u.reg 0) (u.reg 24) (u.reg 25) z.entries n a
  fee : fastSplitter.openPhi z.entries n = z.splitterPhi + K_step*m
  le : m ≤ 4*z.entries.length+4

theorem Restored.change (out : Restored s u z a n m gone) (rd : Ready s.heap z w)
    (small : m ≤ 4) :
    Change z (opened z z.polarity z.inner z.keys (u.reg 0) n a) m gone := by
  refine ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,?_,by simp [opened],by simp [opened],out.keys,?_,out.gone_at,?_,small⟩
  · simp [Handoff.flags,opened,SiteData.flags,rd.unused.1,rd.unused.2]
  · intro i
    simp only [SiteData.ids,opened,out.keys,List.mem_append,Finset.mem_toList,Finset.mem_sdiff]
    have sep := (List.nodup_append.mp rd.distinct).2.2
    simp only [List.mem_append] at sep
    have off := fun hit (g : i ∈ gone) => sep i hit i
      (Finset.mem_toList.mpr (Finmap.mem_keys.mpr (out.gone_at i g).2)) rfl
    tauto
  change rate_sp * fastSplitter.openPhi z.entries n + I_walk*z.inner.length = _
  rw [out.fee,Nat.mul_add,siteReserve,surcharge]
  omega

theorem Restored.install (out : Restored s u z a n m gone) (rd : Ready s.heap z w)
    (pos : s.reg 32 = .ptr z.addr) (small : m ≤ 4) :
    ∃ t y, ((directFinish z.polarity).toRoutine 8).Runs u t 33 u.size ∧ Done s t z y w m gone := by
  obtain ⟨l,r,old⟩ := rd.rows
  have row := old.move (g:=u.heap) fun i k => out.same i fun hit =>
    rd.off i k (Finmap.mem_keys.mpr (out.gone_at i hit).2)
  obtain ⟨t,g,ev,part,eq,rows,away,next⟩ := directFinish_exec
    ((out.keep 32 (by decide)).trans pos) (whole _) row rd.unique z.polarity z.inner z.keys n a
  have same : t.heap = g := part.eq.trans Finmap.union_empty
  rw [out.keep 33 (by decide),out.keep 34 (by decide),
    out.keep 35 (by decide),out.keep 36 (by decide)] at rows
  refine ⟨t,_,(Step.sound _ _ ev).1,fun i hi =>
    (finish_above ev i hi).trans (out.keep _ (by omega)),next,out.change rd small,
    ⟨⟨_,_,same.symm ▸ rows,⟨n,out.tree,rfl⟩⟩,?_⟩,⟨same ▸ ?_,?_,?_,?_⟩⟩
  · intro i r lk
    have sub : i ∈ z.storage.keys := (Finset.mem_sdiff.mp (out.keys ▸
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (show a.lookup i = some r from lk))) :
      i ∈ z.storage.keys \ gone)).1
    exact part.read ((away _ (fun m => rd.off _ m sub)).trans (out.stored _ _ lk))
  · exact eq.trans out.heap
  · intro i off
    simp only [List.flatMap_singleton] at off
    rw [same,away _ (mt key_id off),out.same _ (fun m => off (storage_id (out.gone_at _ m).2))]
  · intro i hit
    obtain ⟨_,mem⟩ := out.gone_at i hit
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp mem
    exact ⟨Finmap.mem_of_lookup_eq_some (rd.stored _ _ lk),by simpa using storage_id mem⟩
  intro i off hit
  rw [same,away i (by simpa using off),out.same _ hit]

end DCH.Unified.Merger.DisjointCoreWindow.Opening
