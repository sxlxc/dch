module

public import DCH.Parametric.NavigationProtectedRefresh
public import DCH.Parametric.NavigationAttach
import Mathlib.Tactic

/-! Swap a resident's navigation arena. The stable six-field base
header supplies the old allocation-list head and receives both the
new sidecar and the new list head. Every record in the old list is
physically released. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRetirement
open PointerMachine HeapFrame Arena BTree Merger.Physical.BridgeCode
open PageEditMachine (Kept)
open PageCollectMachine (Indexed)
open Incremental.ResidentBase (Image)
open scoped Classical

abbrev Mem := PointerMachine.Store 46 6
abbrev Code := Script 46 6
def select : Code := ops [.read 45 1 37,.assignment (.copy 41 38),.read 37 5 41,.assignment (.clear 44)]
def commit : Code := ops [.write 37 3 22,.write 37 5 38,.assignment (.copy 38 41)]
def program : Routine 46 6 := .seq 0 (select.code 0) (.seq 0 ((Arena.sweep 41 4).bank 1) (commit.code 0))

def Foreign (rows : List ℕ) (resident address : ℕ) (image : Image) :=
  resident∉rows ∧ address∉rows ∧ ∀i∈image.rows,i∉rows

structure Owned (h : Rows 6) (address : ℕ) (rows : List ℕ) : Prop where
  managed : Managed h rows
  head : ∃hdr,h.lookup address=some hdr ∧ hdr 5=front rows .nil

theorem Managed.move {h k : Rows 6} {xs} (ok : Managed h xs) (same : ∀i∈xs,k.lookup i=h.lookup i) : Managed k xs := by
  refine ⟨ok.nodup,?_,ok.thread.mono ?_⟩
  · intro i hi
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (ok.live hi))
    exact Finmap.mem_of_lookup_eq_some ((same i (List.mem_toFinset.mp hi)).trans rd)
  · intro i hi;simp only [Arena.metadata,same i hi]

theorem Owned.move {h k : Rows 6} {a xs} (ok : Owned h a xs)
    (head : k.lookup a=h.lookup a) (same : ∀i∈xs,k.lookup i=h.lookup i) : Owned k a xs := by
  obtain ⟨hd,rd,link⟩ := ok.head;exact ⟨Managed.move ok.managed same,_,head.trans rd,link⟩

theorem base_move {h k : Rows 6} {r a v n} (base : Parametric.SecondaryHeader.At h r a v n)
    (page : k.lookup r=h.lookup r) (root : k.lookup a=h.lookup a) (same : ∀i∈v.rows,k.lookup i=h.lookup i) :
    Parametric.SecondaryHeader.At k r a v n := by
  obtain ⟨pr,rd,vert,ct⟩ := base.ports
  obtain ⟨hr,hd,typed⟩ := base.header
  exact ⟨⟨_,page.trans rd,vert,ct⟩,⟨_,root.trans hd,typed⟩,base.state.mono same,base.distinct,
    base.resident_external,base.header_external,base.count⟩

theorem retire_runs {α β : Type} (child childSlot : α→ℕ) (parent parentSlot : β→ℕ)
    (s : Mem) (node : β) (store : RecordKeys.Store α) (old ns : List ℕ) {fb tag side lo hi a image history}
    (base : Parametric.SecondaryHeader.At s.heap (parent node) a image history) (owned : Owned s.heap a old)
    (private_ : Foreign old (parent node) a image) (new_ : Managed s.heap ns)
    (separate : ∀i∈ns,i∉old ∧ i≠a)
    (nav : NavigationSidecar.At child childSlot fb tag (Arena.clearedRows (Arena.project s.heap) (a::old)) store side lo hi)
    (idx : Indexed parent (Arena.clearedRows (Arena.project s.heap) (a::old)) (.tip (PageResidentMachine.item node store.dir)))
    (name : parentSlot node=lo) (resident : s.reg 45=.ptr (parent node)) (root : s.reg 22=.ptr side)
    (atLo : s.reg 0=.ptr lo) (atHi : s.reg 21=.ptr hi) (newHead : s.reg 41=front ns .nil) :
    ∃ u,program.Runs s u (4*old.length+17) s.size ∧ u.size+old.length=s.size ∧ Owned u.heap a ns ∧
      Parametric.SecondaryHeader.At u.heap (parent node) a image history ∧
      NavigationSidecar.At child childSlot fb tag (Arena.project u.heap) store side lo hi ∧
      NavigationBuildMachine.Bounds parent parentSlot fb tag (Arena.project u.heap) (PageResidentMachine.item node store.dir) ∧
      u.reg 0=.ptr lo ∧ u.reg 21=.ptr hi ∧ u.reg 22=.ptr side ∧ u.reg 41=front ns .nil ∧
      (∀ i∈old,u.heap.lookup i=none) ∧ (∀i,i≠a → i∉old → u.heap.lookup i=s.heap.lookup i) ∧ u.heap.keys=s.heap.keys\old.toFinset ∧ u.reg 45=s.reg 45 ∧
      HierarchySeekMachine.Held (Arena.project u.heap) a 3 (.ptr side) := by
  obtain ⟨page,read,pointer,both⟩ := base.ports
  obtain ⟨hdr,headRead,typed⟩ := base.header
  obtain ⟨hr,hd,link⟩ := owned.head
  rw [headRead] at hd;obtain rfl := Option.some.inj hd
  let t := (((s.put 37 (.ptr a)).put 38 (front ns .nil)).put 41 (front old .nil)).put 44 .nil
  have args : select.exec s=some t := by simp [select,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,
    t,resident,read,pointer,newHead,headRead,link]
  obtain ⟨m,run,heap,_,_,pass⟩ := Arena.Managed.sweep (s:=t.base (K:=1)) owned.managed rfl rfl
  let b := m.extend (t.extra (K:=1) (R:=45))
  have actual := (Arena.sweep 41 4).bank_runs (t.extra (K:=1) (R:=45)) run
  rw [Store.extend_base] at actual
  have clean : b.heap=Arena.clearedRows s.heap old := heap
  have kept (i) (outside : i∉old) : b.heap.lookup i=s.heap.lookup i := by rw [clean,Arena.clearedRows_lookup,ite_eq_right outside]
  have atHeader : b.heap.lookup a=some hdr := (kept _ private_.2.1).trans headRead
  have atAddr : b.reg 37=.ptr a := pass 37
  have front_ : b.reg 38=front ns .nil := pass 38
  have side_ : b.reg 22=.ptr side := (pass 22).trans root
  let final := Function.update (Function.update hdr 3 (.ptr side)) 5 (front ns .nil)
  let u : Mem := ⟨Function.update b.reg 41 (front ns .nil),b.heap.insert a final⟩
  have pub : commit.exec b=some u := by simp [commit,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,u,final,atHeader,atAddr,front_,side_]
  obtain ⟨end_,size⟩ := commit.sound 0 pub
  have rest {i} (other : i≠a) (live : i∉old) : u.heap.lookup i=s.heap.lookup i :=
    (Finmap.lookup_insert_of_ne _ other).trans (kept _ live)
  have all_ : Kept (Arena.clearedRows (Arena.project s.heap) (a::old)) (Arena.project u.heap) := by
    intro i r rd
    rw [Arena.clearedRows_lookup] at rd
    split at rd
    · contradiction
    · rename_i ne
      have apart : i≠a ∧ i∉old := by simpa only [List.mem_cons,not_or] using ne
      simpa only [Arena.project_lookup,rest apart.1 apart.2] using (show (Arena.project s.heap).lookup i=some r from rd)
  have current : Parametric.SecondaryHeader.At u.heap (parent node) a image history :=
    ⟨⟨_,(rest base.distinct private_.1).trans read,pointer,both⟩,⟨_,Finmap.lookup_insert _,typed.1,typed.2.1,typed.2.2.1,typed.2.2.2⟩,
      base.state.mono (fun i mem => rest (fun e => base.header_external (e ▸ mem)) (private_.2.2 i mem)),
      base.distinct,base.resident_external,base.header_external,base.count⟩
  have next : Owned u.heap a ns := ⟨Managed.move new_ (fun i mem => rest (separate i mem).2 (separate i mem).1),
    _,Finmap.lookup_insert _,rfl⟩
  have out := nav.mono all_
  obtain ⟨_,_,_,sidecar,_,low,high,_,vl,vr⟩ := out.get
  have pageRead : (Arena.project u.heap).lookup (parent node)=some (Arena.dataFields page) := by
    rw [Arena.project_lookup,rest base.distinct private_.1,read];rfl
  have core : (Arena.project u.heap).lookup a=some (Arena.dataFields final) := by
    rw [Arena.project_lookup,show u.heap.lookup a=some final from Finmap.lookup_insert _];rfl
  have bounds : NavigationBuildMachine.Bounds parent parentSlot fb tag (Arena.project u.heap) (PageResidentMachine.item node store.dir) :=
    ⟨idx.mono all_,a,side,hi,⟨_,pageRead,pointer⟩,⟨_,core,rfl⟩,⟨_,sidecar,by change Word.ptr lo=.ptr (parentSlot node);rw [name]⟩,
      ⟨_,sidecar,rfl⟩,name ▸ low,high,vl,vr⟩
  have bs : b.size+old.length=s.size := by
    change b.heap.keys.card+old.length=s.heap.keys.card
    rw [clean,NavigationProtectedRefresh.cleared_keys,Finset.card_sdiff_of_subset owned.managed.live,List.toFinset_card_of_nodup owned.managed.nodup]
    have le := Finset.card_le_card owned.managed.live
    rw [List.toFinset_card_of_nodup owned.managed.nodup] at le;omega
  have full := Routine.seq_runs 0 (select.sound 0 args).1 (Routine.seq_runs 0 actual end_)
  refine ⟨u,full.mono ?_ ?_,by omega,next,current,out,bounds,(pass 0).trans atLo,(pass 21).trans atHi,side_,rfl,?_,fun _ x y => rest x y,?_,rfl,⟨_,core,rfl⟩⟩
  · change 8+1+(4*old.length+1+1+6)≤4*old.length+17;omega
  · change max s.size (max s.size b.size)≤s.size;omega
  · intro i gone
    have ne : i≠a := fun e => private_.2.1 (e ▸ gone)
    change (b.heap.insert a final).lookup i=none
    rw [Finmap.lookup_insert_of_ne _ ne,clean,Arena.clearedRows_lookup,ite_eq_left gone]
  · rw [← NavigationProtectedRefresh.cleared_keys,← clean]
    ext j;change j∈(b.heap.insert a final).keys ↔ j∈b.heap.keys
    by_cases same : j=a
    · subst j;simp [Finmap.mem_keys,Finmap.mem_of_lookup_eq_some atHeader]
    · simp [Finmap.mem_keys,same]

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRetirement
