module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSiteRead
import Mathlib.Tactic

/-! Allocate the next construction-site descriptor, storing the station pointer, two adjacent clipped sample pointers, the homogeneous projection, and the preceding descriptor pointer. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def frameWrites : Code := .seq (store3 0 1 2 146 147 148) <| .seq (store3 3 4 5 159 160 161) <|
  .seq (putField 183 7 149) (assign (.copy 183 149))
def framePush : Routine R F := .seq 5 (allocate 183) (frameWrites.code 5)

structure Descriptor (h : Storage) (tip preceding a b node : Word) (value : Point) where
  id : ℕ
  port : tip=.ptr id
  prev : read h id 7=some preceding
  low : read h id 0=some a
  high : read h id 1=some b
  guard : read h id 2=some node
  sample : Sample h id value

def Descriptor.grow {h k tip prev a b z p} (row : Descriptor h tip prev a b z p) (g : Grows h k) :
    Descriptor k tip prev a b z p :=
  ⟨row.id,row.port,g.read row.prev,g.read row.low,g.read row.high,g.read row.guard,g.sample row.sample⟩

theorem push_frame (s : Mem) {p} (out : Output s p 159 160 161) :
    ∃t,framePush.Runs s t 17 (s.size+1) ∧ t.size=s.size+1 ∧ Grows s.heap t.heap ∧
      (∃r : Descriptor t.heap (t.reg 149) (s.reg 149) (s.reg 146) (s.reg 147) (s.reg 148) p,
        r.id∉s.heap.keys) ∧ ∀i : Reg,i≠149 → i≠183 → t.reg i=s.reg i := by
  let u := allocation s 183
  let i := fresh s
  have unused : i∉s.heap.keys := fresh_unused s
  have ptr : u.reg 183=.ptr i := by simp [u,i,allocation]
  have keys : u.heap.keys=insert i s.heap.keys := by simp [u,i,allocation,insertKeys]
  have live : i∈u.heap.keys := keys ▸ Finset.mem_insert_self ..
  have sz : u.size=s.size+1 := by rw [Store.size,keys,Finset.card_insert_of_notMem unused];rfl
  have saved (j : Reg) (off : j≠183) : u.reg j=s.reg j := Function.update_of_ne off ..
  have growth : Grows s.heap u.heap := by
    refine ⟨fun j old => keys ▸ Finset.mem_insert_of_mem old,?_⟩
    intro j old f
    have ne : j≠i := fun e => unused (e ▸ old)
    simp only [u,i,allocation,FingerTree.Code.read,Finmap.lookup_insert_of_ne _ ne]
  obtain ⟨v,write,regs,kv,lo,hi,guard,frame⟩ := store_three u i ptr live 0 1 2 (by decide) (by decide) (by decide) 146 147 148
  obtain ⟨w,store,kept,kw,hx,hy,hd,rest⟩ := store_three v i (regs ▸ ptr) (kv ▸ live) 3 4 5
    (by decide) (by decide) (by decide) 159 160 161
  let z : Mem := {w with heap:=setField w.heap i 7 (w.reg 149)}
  let t := z.put 149 (.ptr i)
  have wp : w.reg 183=.ptr i := kept ▸ regs ▸ ptr
  have wl : i∈w.heap.keys := kw ▸ kv ▸ live
  have link : (putField 183 7 149 : Code).exec w=some z := putField_exec wp wl
  have advance : (assign (.copy 183 149) : Code).exec z=some t := by
    change some (z.put 149 (w.reg 183))=some (z.put 149 (.ptr i))
    rw [wp]
  have ex : frameWrites.exec u=some t := by
    simp only [frameWrites,Script.exec,write,store,Option.bind_some,link,advance]
  have exec := Routine.seq_runs 5 (allocate_runs s 183) (frameWrites.sound 5 ex).1
  have tk : t.heap.keys=u.heap.keys := (set_keys ..).trans (kw.trans kv)
  have keep : Grows s.heap t.heap := by
    refine ⟨fun j old => tk ▸ growth.1 old,?_⟩
    intro j old f
    have ne : j≠i := fun e => unused (e ▸ old)
    exact (read_set_other _ _ _ _ _ _ (.inl ne)).trans ((rest _ _ (.inl ne)).trans
      ((frame _ _ (.inl ne)).trans (growth.2 _ old _)))
  have rv (j : Reg) (ne : j≠183) := (congrFun regs j).trans (saved j ne)
  have rw_ (j : Reg) (ne : j≠183) := (congrFun kept j).trans (rv j ne)
  have post (f : Fin 9) (ne : f≠7) : read t.heap i f=read w.heap i f := read_set_other _ _ _ _ _ _ (.inr ne)
  have sample : Sample t.heap i p := ⟨out.values,out.correct,
    (post _ (by decide)).trans (hx.trans (congrArg some ((rv _ (by decide)).trans out.x))),
    (post _ (by decide)).trans (hy.trans (congrArg some ((rv _ (by decide)).trans out.y))),
    (post _ (by decide)).trans (hd.trans (congrArg some ((rv _ (by decide)).trans out.scale)))⟩
  have previous : read t.heap i 7=some (s.reg 149) := (set_read wl ..).trans
    (by simpa only [and_self,ite_true] using congrArg some (rw_ 149 (by decide)))
  refine ⟨t,exec.mono (by decide) (by rw [sz];simp),by simpa only [Store.size,tk] using sz,keep,
    ⟨⟨i,rfl,previous,?_,?_,?_,sample⟩,unused⟩,fun j a b => (Function.update_of_ne a ..).trans (rw_ j b)⟩
  · exact (post _ (by decide)).trans ((rest _ _ (.inr (by decide))).trans lo)
  · exact (post _ (by decide)).trans ((rest _ _ (.inr (by decide))).trans hi)
  exact (post _ (by decide)).trans ((rest _ _ (.inr (by decide))).trans guard)

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
