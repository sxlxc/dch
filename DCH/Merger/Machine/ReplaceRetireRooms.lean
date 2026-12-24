module

public import DCH.Merger.Machine.ReplacePacketRooms
public import DCH.Merger.Machine.BridgeBypassRelease

/-! At the end of bridge rebinding, release the deleted pivot and both
of its permanent incidence rooms. All five addresses are recovered from
the saved pivot and outgoing-room ports. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Rooms
open PointerMachine FingerTree.Code SourceSplice BridgeCode Capture
open scoped Classical

def discard : List Reg→Routine R F
  | [] => .skip R F
  | r::rs => .seq 5 (releaseAt r) (discard rs)

theorem discard_runs (s : Mem) (regs : List Reg) (ids : List ℕ) (ptrs : regs.map s.reg=ids.map Word.ptr)
    (live : ∀i∈ids,i∈s.heap.keys) (nd : ids.Nodup) :
    (discard regs).Runs s {s with heap:=eraseAll s.heap ids} (2*ids.length+1) s.size ∧
      (eraseAll s.heap ids).keys.card+ids.length=s.size := by
  induction regs generalizing s ids with
  | nil =>
    cases ids with
    | nil => exact ⟨(Routine.skip_runs s).mono (by decide) le_rfl,rfl⟩
    | cons => simp at ptrs
  | cons r rs ih =>
    cases ids with
    | nil => simp at ptrs
    | cons i ids =>
      obtain ⟨pos,tail⟩ := List.cons.inj ptrs
      have ready := live i List.mem_cons_self
      have one := release_at s r pos ready
      have next : ∀j∈ids,j∈(s.heap.erase i).keys := by
        intro j hj;rw [Finmap.keys_erase];exact Finset.mem_erase.mpr ⟨fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hj),live j (.tail _ hj)⟩
      obtain ⟨rest,len⟩ := ih ({s with heap:=s.heap.erase i}) ids tail next (List.nodup_cons.mp nd).2
      have rem : (s.heap.erase i).keys.card+1=s.size := by rw [Finmap.keys_erase];exact Finset.card_erase_add_one ready
      refine ⟨(Routine.seq_runs 5 one rest).mono (by simp;omega) (by change max s.size (s.heap.erase i).keys.card≤_;omega),?_⟩
      change (eraseAll (s.heap.erase i) ids).keys.card+_=_
      change (eraseAll (s.heap.erase i) ids).keys.card+ids.length=(s.heap.erase i).keys.card at len
      simp only [List.length_cons];omega

def retiringAddresses (d : Bool) : Code :=
  .seq (load 0 (SharedHandle.side d) 62) (.seq (load 62 0 63) (load 49 3 64))
def retireRooms (d : Bool) : Routine R F := .seq 5 ((retiringAddresses d).code 5) (discard [62,63,0,64,49])

theorem retire_rooms (d : Bool) (s : Mem) (handle : ℕ) (q : Cell) (i o : ℕ)
    (arg : s.reg 0=.ptr handle) (out : s.reg 49=.ptr o) (occ : read s.heap handle (SharedHandle.side d)=some (.ptr q.addr))
    (pay : HasPayload s.heap q) (other : read s.heap o 3=some (.ptr i)) (resident : i∈s.heap.keys)
    (separate : [q.addr,q.base,handle,i,o].Nodup) :
    ∃ t,(retireRooms d).Runs s t 17 s.size ∧ t.size+5=s.size ∧
      t.heap=eraseAll s.heap [q.addr,q.base,handle,i,o] ∧ ∀k : Reg,k∉[62,63,64] → t.reg k=s.reg k := by
  let a := s.put 62 (.ptr q.addr)
  let b := a.put 63 (.ptr q.base)
  let c := b.put 64 (.ptr i)
  have one : (load 0 (SharedHandle.side d) 62 : Code).exec s=some a := read_exec arg occ
  have two : (load 62 0 63 : Code).exec a=some b := read_exec rfl pay.1
  have three : (load 49 3 64 : Code).exec b=some c := read_exec (show b.reg 49=.ptr o from out) other
  have init : (retiringAddresses d).exec s=some c := by simp only [retiringAddresses,Script.exec,one,two,three,Option.bind_some]
  have ports : ([62,63,0,64,49] : List Reg).map c.reg=[q.addr,q.base,handle,i,o].map Word.ptr := by
    simp [a,b,c,Store.put,arg,out]
  have live : ∀z∈[q.addr,q.base,handle,i,o],z∈c.heap.keys := by
    obtain ⟨row,lk,_,_⟩ := pay.2
    intro z hz;simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact SharedHandle.Retained.read_live pay.1
    · exact Finmap.mem_of_lookup_eq_some lk
    · exact SharedHandle.Retained.read_live occ
    · exact resident
    · exact SharedHandle.Retained.read_live other
  obtain ⟨free,length⟩ := discard_runs c _ _ ports live separate
  have full := Routine.seq_runs 5 ((retiringAddresses d).sound 5 init).1 free
  exact ⟨_,full.mono (by change 5+1+(2*5+1)≤17;decide) (by simp only [c,b,a,Store.put,Store.size,max_self,le_refl]),length,rfl,fun k hk => by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
    simp [a,b,c,Store.put,hk]⟩

end DCH.Merger.Physical.PaperReplace.Rooms
