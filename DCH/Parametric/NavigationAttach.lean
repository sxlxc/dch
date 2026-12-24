module

public import DCH.Parametric.NavigationSidecar
public import DCH.Parametric.SecondaryHeader
import Mathlib.Tactic

/-! Attach a historical extent sidecar to the persistent six-field
secondary header. The operation preserves the native geometric index,
its stable input rows, its historical count and the other residents. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationAttach
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept)
open PageCollectMachine (Indexed)
open Incremental.ResidentBase (Image)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Mem := PointerMachine.Store 39 6
def code : Script 39 6 := ops [.read 0 1 37,.write 37 3 1]
def program := code.code 0

theorem attach_runs {α β : Type} (child childSlot : α→ℕ) (parent parentSlot : β→ℕ)
    (s : Mem) (node : β) (store : RecordKeys.Store α) {fb tag side lo hi address image history}
    (base : Parametric.SecondaryHeader.At s.heap (parent node) address image history)
    (nav : NavigationSidecar.At child childSlot fb tag ((Arena.project s.heap).erase address) store side lo hi)
    (index : Indexed parent ((Arena.project s.heap).erase address) (.tip (PageResidentMachine.item node store.dir)))
    (key : parentSlot node=lo) (ptr : s.reg 0=.ptr (parent node)) (extent : s.reg 1=.ptr side) :
    ∃ u,program.Runs s u 4 s.size ∧ u.size=s.size ∧ Parametric.SecondaryHeader.At u.heap (parent node) address image history ∧
      NavigationSidecar.At child childSlot fb tag (Arena.project u.heap) store side lo hi ∧
      NavigationBuildMachine.Bounds parent parentSlot fb tag (Arena.project u.heap) (PageResidentMachine.item node store.dir) ∧
      Kept ((Arena.project s.heap).erase address) (Arena.project u.heap) ∧
      (∀ j≠address,u.heap.lookup j=s.heap.lookup j) := by
  obtain ⟨page,rd,basePtr,also⟩ := base.ports
  obtain ⟨hdr,read,rt,arena,input,clock⟩ := base.header
  let patched := Function.update hdr 3 (.ptr side)
  let u : Mem := ⟨Function.update s.reg 37 (.ptr address),s.heap.insert address patched⟩
  have ev : code.exec s=some u := by simp [code,ops,Script.exec,Atom.exec,Store.put,u,patched,ptr,extent,rd,basePtr,read,Function.update]
  obtain ⟨run,size⟩ := code.sound 0 ev
  have frame (i) (ne : i≠address) : u.heap.lookup i=s.heap.lookup i := Finmap.lookup_insert_of_ne _ ne
  have keep : Kept ((Arena.project s.heap).erase address) (Arena.project u.heap) := by
    intro i r hit
    by_cases eq : i=address
    · subst i;simp at hit
    · rw [Finmap.lookup_erase_ne eq] at hit
      rw [Arena.project_lookup,frame i eq,← Arena.project_lookup];exact hit
  have state : Parametric.SecondaryHeader.At u.heap (parent node) address image history :=
    ⟨⟨page,(frame _ base.distinct).trans rd,basePtr,also⟩,⟨patched,Finmap.lookup_insert _,rt,arena,input,clock⟩,
      base.state.mono (fun i mem => frame _ (fun eq => base.header_external (eq ▸ mem))),
      base.distinct,base.resident_external,base.header_external,base.count⟩
  have out := nav.mono keep
  obtain ⟨nr,d,w,sidecar,_,low,high,_,vl,vh⟩ := out.get
  have owner : (Arena.project u.heap).lookup (parent node)=some (Arena.dataFields page) := by
    rw [Arena.project_lookup,frame _ base.distinct,rd];rfl
  have core : (Arena.project u.heap).lookup address=some (Arena.dataFields patched) := by
    rw [Arena.project_lookup,show u.heap.lookup address=some patched from Finmap.lookup_insert _];rfl
  exact ⟨u,run,size,state,out,⟨index.mono keep,address,side,hi,⟨_,owner,basePtr⟩,⟨_,core,rfl⟩,
    ⟨_,sidecar,by change Word.ptr lo=.ptr (parentSlot node);rw [key]⟩,⟨_,sidecar,rfl⟩,key ▸ low,high,vl,vh⟩,keep,frame⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationAttach
