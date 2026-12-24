module
public import DCH.Unified.Merger.SpineFront.OwnerFetch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Crossing
open ArchivePath Extract
open FingerTree24Mut (Step)

variable {x : Data} {base g h f : Heap} {root : ℕ} {tab : IncidentTable}
  {a : Anchors} {lo hi : Loc} {b : Bool} {s : State} {I : Inputs} {K : Finset Point} {u : Name}

theorem snapshot_runs (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (logic : Logical x I K u) (near : DisjointCoreFront.Neighbors x b a lo hi)
    (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr a.pivot.addr) (top : s.reg 31 = .ptr root) :
    ∃ t, (snapshot.toRoutine 0).Runs s t 64 s.size ∧ t.heap = s.heap ∧
      t.reg 4 = .ptr a.pivot.cache ∧ t.reg 9 = .ptr (tab a.pivot).addr ∧ Snapshot x lo a.pivot hi root t.reg := by
  obtain ⟨v,go,hp,nil,rootPtr,cache,node,idx,inputs,img⟩ := sample_exec live ov near sp ptr
  obtain ⟨t,ev,he,keep,link⟩ := fetch_exec (s:=v) (js:=slots) live ov (hp.symm ▸ sp)
    nil (List.Subset.refl _) (by decide) inputs
  have exec : snapshot.exec s = some t := by rw [snapshot,Step.exec,go];exact ev
  have run := (Step.sound _ 0 exec).1
  have price : snapshot.cost ≤ 64 ∧ snapshot.allocs = 0 := by decide
  rw [price.2,Nat.add_zero] at run
  refine ⟨t,run.mono price.1 le_rfl,he.trans hp,(keep 4 (by decide)).trans cache,(keep 9 (by decide)).trans idx,
    (keep 31 (by decide)).trans (rootPtr.trans top),(keep 46 (by decide)).trans node,?_,?_,?_⟩
  · intro j m
    rw [keep _ ((show ∀ j ∈ slots, src j ∉ slots by decide) j m)]
    exact link j m
  · intro j m
    rcases link j m with ⟨_,n⟩|⟨_,_,_,_,_,e⟩
    · exact .inl n
    exact .inr ⟨_,e⟩
  intro i
  rw [selected,ownerSites_iff]
  have rawEq : raw = slots.map src := rfl
  constructor
  · intro hit
    obtain ⟨j,m,e⟩ := List.mem_map.mp hit
    rcases link j m with ⟨_,n⟩|⟨z,mz,o,own,ptr,addr⟩
    · rw [n] at e;contradiction
    have mo : o.addr ∈ (damageOwners x lo a.pivot hi).image OwnerRec.addr := by
      apply (img _).mp
      rw [rawEq,List.map_map]
      exact List.mem_map.mpr ⟨_,m,ptr⟩
    obtain ⟨q,mq,eq⟩ := Finset.mem_image.mp mo
    have mem : o ∈ owners x := List.mem_filterMap.mpr ⟨_,mz,own⟩
    exact ⟨_,mz,_,own,owner_injective live.graph logic (owners_mem mq) mem eq ▸ mq,
      Word.ptr.inj (e.symm.trans addr)⟩
  rintro ⟨z,mz,o,own,mo,rfl⟩
  have hit := (img _).mpr (Finset.mem_image_of_mem OwnerRec.addr mo)
  rw [rawEq,List.map_map] at hit
  obtain ⟨j,m,ptr⟩ := List.mem_map.mp hit
  change v.reg (src j) = _ at ptr
  rcases link j m with ⟨n,_⟩|⟨y,my,q,oq,pq,addr⟩
  · rw [n] at ptr;contradiction
  have eq := (site_owner_apart live.graph my oq mz own).2.mpr (Word.ptr.inj (pq.symm.trans ptr))
  exact List.mem_map.mpr ⟨_,m,by rw [addr,eq]⟩

end Crossing

end DCH.Unified.Merger.SpineFront
