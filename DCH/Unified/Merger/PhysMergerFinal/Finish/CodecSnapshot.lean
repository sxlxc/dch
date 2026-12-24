module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecJoin
import Mathlib.Tactic

/-! Store an exact bridge damage snapshot before freeing a buried pivot on the compressed tape. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Crossing

def bypass {R : ℕ} : Step R 10 → Bool
  | .skip | .clear _ | .copy _ _ => true
  | .read _ f _ => f != 7
  | .seq p q | .ifEq _ _ p q => bypass p && bypass q
  | _ => false

theorem bypass_exec {R : ℕ} {c : Step R 10} (ok : bypass c = true)
    {m n : Store R 10} {tape : Heap} (run : c.exec m = some n)
    (read : ∀ i row, m.heap.lookup i = some row →
      ∃ q, tape.lookup i = some q ∧ ∀ j : Fin 10, j ≠ 7 → q j = row j) :
    n.heap = m.heap ∧ c.exec ⟨m.reg,tape⟩ = some ⟨n.reg,tape⟩ := by
  induction c generalizing m n with
  | seq a b left right =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    rw [Step.exec,Option.bind_eq_some_iff] at run
    obtain ⟨u,go,ev⟩ := run
    obtain ⟨hp,eq⟩ := left l go read
    obtain ⟨out,eq'⟩ := right r ev (by rw [hp];exact read)
    exact ⟨out.trans hp,by rw [Step.exec,eq];exact eq'⟩
  | ifEq i j a b left right =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    rw [Step.exec] at run ⊢
    split at run
    · rw [ite_eq_left (by assumption)];exact left l run read
    rw [ite_eq_right (by assumption)];exact right r run read
  | read p f d =>
    have ne : f ≠ 7 := by simpa [bypass] using ok
    cases eq : m.reg p <;> simp [Step.exec,eq] at run
    rename_i i
    cases hit : m.heap.lookup i with
    | none => simp [hit] at run
    | some row =>
      simp [hit] at run
      obtain ⟨q,rd,fields⟩ := read _ _ hit
      subst n
      exact ⟨rfl,by simp [Step.exec,eq,rd,fields _ ne,Store.put]⟩
  | skip | clear | copy =>
    obtain rfl := Option.some.inj run
    exact ⟨rfl,rfl⟩
  | const | write | free | alloc | ifLt => contradiction

variable {s : ArchivePath.State}

theorem snapshot_exec (live : LiveGraph x root base g tab) (ov : SpineOverlay x g h)
    (logic : Logical x I K u) (near : DisjointCoreFront.Neighbors x b a lo hi)
    (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr a.pivot.addr) (top : s.reg 31 = .ptr root) :
    ∃ t, snapshot.exec s = some t ∧ t.heap = s.heap ∧
      t.reg 4 = .ptr a.pivot.cache ∧ t.reg 9 = .ptr (tab a.pivot).addr ∧ Snapshot x lo a.pivot hi root t.reg := by
  obtain ⟨v,go,hp,nil,rootPtr,cache,node,idx,inputs,img⟩ := sample_exec live.view ov near sp ptr
  obtain ⟨t,ev,he,keep,link⟩ := fetch_exec (s:=v) (js:=Crossing.slots) live.view ov (hp.symm ▸ sp)
    nil (List.Subset.refl _) (by decide) inputs
  have exec : snapshot.exec s = some t := by rw [Crossing.snapshot,Step.exec,go];exact ev
  refine ⟨t,exec,he.trans hp,(keep 4 (by decide)).trans cache,(keep 9 (by decide)).trans idx,
    (keep 31 (by decide)).trans (rootPtr.trans top),(keep 46 (by decide)).trans node,?_,?_,?_⟩
  · intro j m
    rw [keep _ ((show ∀ j ∈ Crossing.slots, src j ∉ Crossing.slots by decide) j m)]
    exact link j m
  · intro j m
    rcases link j m with ⟨_,n⟩|⟨_,_,_,_,_,e⟩
    · exact .inl n
    exact .inr ⟨_,e⟩
  intro i
  rw [Crossing.selected,ownerSites_iff]
  have rawEq : raw = Crossing.slots.map src := rfl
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
    have mem : o ∈ DisjointCoreFront.owners x := List.mem_filterMap.mpr ⟨_,mz,own⟩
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

theorem Inside.snapshot (w : Inside root I J K G u b false p pkt h g x a lo hi)
    (sp : Split s.heap g f) (ptr : s.reg 2 = .ptr (u p)) (top : s.reg 31 = .ptr root) :
    ∃ t, (Crossing.snapshot.toRoutine 0).Runs s t 64 s.size ∧ t.heap = s.heap ∧
      Snapshot x lo a.pivot hi root t.reg := by
  obtain ⟨_,_,_,_,_,_,post⟩ := w.slab
  obtain ⟨_,_,_,live,ov⟩ := post.full w.complete
  let u' : ArchivePath.State := ⟨s.reg,h⟩
  have split : Split u'.heap h ∅ :=
    ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩
  obtain ⟨t,ev,_,_,_,result⟩ := snapshot_exec live ov post.logical post.near split
    (ptr.trans (congrArg Word.ptr w.pointer.symm)) top
  have go : Crossing.snapshot.exec s = some ⟨t.reg,s.heap⟩ :=
    (bypass_exec (tape:=s.heap) (by decide) ev fun _ _ rd =>
      ⟨_,sp.read (w.packed.read rd),fun _ n => compress_other n⟩).2
  have price := (Step.sound _ 0 go).1
  rw [show Crossing.snapshot.allocs = 0 by decide,Nat.add_zero] at price
  exact ⟨_,price.mono (by decide) le_rfl,rfl,result⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
