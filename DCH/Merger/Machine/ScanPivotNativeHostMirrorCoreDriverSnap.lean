module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverSlot
import Mathlib.Tactic

/-! Store the restart samples and interval size at the certificate station. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

open Historical Ordinary
variable {T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd X T G}
  {ps : PayloadState X} {call : PayloadQuery ps p q} {ix : Ordinary.Index}
  {spent : ℕ} {old : Ptr → Bool × Bool} {s t : Mem}

variable {root cursor : Word} {base : Finset ℕ} {fee node : ℕ}


/-- The restart record is retained when the two guards get new exits.
Its count is accumulated while feeding the source segment. -/
structure Snapshot (h : Storage) (node : ℕ) (x y : Word) (n : ℕ) : Prop where
  data : ∃i,read h node 8=some (.ptr i) ∧ read h i 0=some x ∧ read h i 1=some y ∧
    read h i 2=some (.scalar n)

def pin : Code := .seq (store3 0 1 2 148 149 132) (putField 136 8 183)
def snapshot : Routine R F := .seq 5 (BridgeCode.allocate 183) (pin.code 5)

structure Added (h k : Storage) (node : ℕ) : Prop where
  keep : h.keys⊆k.keys
  frame : ∀i∈h.keys,∀f,i≠node ∨ f≠8 → read k i f=read h i f
  size : k.keys.card=h.keys.card+1
  away : ∀i,read k node 8=some (.ptr i) → i∉h.keys

theorem snapshot_runs (arg : s.reg 136=.ptr node) (live : node∈s.heap.keys)
    (count : s.reg 132=.scalar n) :
    ∃t,snapshot.Runs s t 9 (s.size+1) ∧ Added s.heap t.heap node ∧
      Snapshot t.heap node (s.reg 148) (s.reg 149) n ∧
      ∀i : Reg,i≠183 → t.reg i=s.reg i := by
  let u := allocation s 183
  let i := BridgeCode.fresh s
  have unused : i∉s.heap.keys := fresh_unused s
  have ptr : u.reg 183=.ptr i := by simp [u,i,allocation]
  have keys : u.heap.keys=insert i s.heap.keys := by simp [u,i,allocation,insertKeys]
  have hit : i∈u.heap.keys := keys ▸ Finset.mem_insert_self ..
  have sz : u.size=s.size+1 := by rw [Store.size,keys,Finset.card_insert_of_notMem unused];rfl
  have saved (j : Reg) (off : j≠183) : u.reg j=s.reg j := Function.update_of_ne off ..
  obtain ⟨v,write,regs,kv,lo,hi,len,frame⟩ := store_three u i ptr hit 0 1 2
    (by decide) (by decide) (by decide) 148 149 132
  have address : v.reg 136=.ptr node := (congrFun regs 136).trans ((saved _ (by decide)).trans arg)
  have nv : node∈v.heap.keys := by rw [kv,keys];exact Finset.mem_insert_of_mem live
  let t : Mem := {v with heap:=setField v.heap node 8 (v.reg 183)}
  have link : (putField 136 8 183 : Code).exec v=some t := putField_exec address nv
  have go : pin.exec u=some t := by simp only [pin,Script.exec,write,Option.bind_some,link]
  have run := Routine.seq_runs 5 (allocate_runs s 183) (pin.sound 5 go).1
  have eq : t.heap.keys=insert i s.heap.keys := by simp [t,set_keys,kv,keys]
  have off : i≠node := fun e => unused (e ▸ live)
  have rv : v.reg 183=.ptr i := (congrFun regs _).trans ptr
  have post (f : Fin 9) : read t.heap i f=read v.heap i f := read_set_other _ _ _ _ _ _ (.inl off)
  have field : read t.heap node 8=some (.ptr i) := (set_read nv ..).trans (by simp [rv])
  have away (j) (r : read t.heap node 8=some (.ptr j)) : j∉s.heap.keys := by
    have e : i=j := Word.ptr.inj (Option.some.inj (field.symm.trans r))
    exact e ▸ unused
  refine ⟨t,run.mono (by decide) (by rw [sz];simp),⟨fun j m => by rw [eq];exact Finset.mem_insert_of_mem m,?_,by rw [eq,Finset.card_insert_of_notMem unused],away⟩,
    ⟨⟨i,?_,(post 0).trans (lo.trans (congrArg some (saved _ (by decide)))),
    (post 1).trans (hi.trans (congrArg some (saved _ (by decide)))),
    (post 2).trans (len.trans (congrArg some ((saved _ (by decide)).trans count)))⟩⟩,
    fun j ne => (congrFun regs _).trans (saved j ne)⟩
  · intro j m f skip
    have ne : j≠i := fun e => unused (e ▸ m)
    have r : read u.heap j f=read s.heap j f := by simp only [u,i,allocation,FingerTree.Code.read,Finmap.lookup_insert_of_ne _ ne]
    exact (read_set_other _ _ _ _ _ _ skip).trans ((frame _ _ (.inl ne)).trans r)
  · exact (set_read nv ..).trans (by simp [rv])

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
