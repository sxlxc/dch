module

public import DCH.Merger.Machine.LostEqualityMaintain
public import DCH.Merger.Machine.LostEqualityMarginsSelected
public import DCH.Merger.Machine.ReplaceRoomImage

/-! A shared equality keeps one public address. Its two private cells
hold independent incoming-site pointers for the two oriented archives.
New proposal rows attach those cells after the transient proposal walk. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Historical
open BridgeCode.Capture
open scoped Classical

structure OwnerPair where
  publicId : ℕ
  first : ℕ
  second : ℕ

def OwnerPair.cell (p : OwnerPair) (side : Bool) := if side then p.second else p.first

structure OwnerPair.Stored (p : OwnerPair) (h : Storage) : Prop where
  root : read h p.publicId 8=some (.ptr p.first)
  second : read h p.first 3=some (.ptr p.second)
  live : p.second∈h.keys
  distinct : p.first≠p.second

def saveOwnerWord : Code := load 0 7 76
def moveOwnerWord : Code := .seq (load 0 7 74) <| .seq (putField 0 8 74) (putField 0 7 76)
def newOwners : Routine R F := .seq 5 (saveOwnerWord.code 5) (.seq 5 attachRooms (moveOwnerWord.code 5))

theorem new_owners (s : Mem) (e : ℕ) (at_ : s.reg 0=.ptr e) (live : e∈s.heap.keys) :
    ∃t left right,newOwners.Runs s t 15 (s.size+2) ∧ (OwnerPair.mk e left right).Stored t.heap ∧
      left∉s.heap.keys ∧ right∉s.heap.keys ∧ read t.heap left 8=some .nil ∧ read t.heap right 8=some .nil ∧
      t.size=s.size+2 ∧ (∀i∈s.heap.keys,∀f,i≠e ∨ f≠8 → read t.heap i f=read s.heap i f) ∧
      ∀j : Reg,j∉[34,35,74,76] → t.reg j=s.reg j := by
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  have orig : read s.heap e 7=some (row 7) := by simp [FingerTree.Code.read,lk]
  let k := s.put 76 (row 7)
  have save : saveOwnerWord.exec s=some k := read_exec at_ orig
  obtain ⟨u,l,r,alloc,fl,fr,ne,img,slots,bl,br,keep⟩ := attach_rooms k e at_ live
  let pair : Rooms.Pair := ⟨e,l,r⟩
  have fresh : pair.Fresh s.heap := ⟨live,fl,fr,ne⟩
  have state : u.heap=pair.install s.heap := img
  have read0 := (keep 0 (by decide) (by decide)).trans at_
  let v := u.put 74 (.ptr l)
  let w : Mem := {v with heap:=setField v.heap e 8 (.ptr l)}
  let t : Mem := {w with heap:=setField w.heap e 7 (row 7)}
  have eU := Retained.read_live slots.first
  have eV : e∈v.heap.keys := eU
  have eW : e∈w.heap.keys := by simpa only [w,set_keys] using eV
  have rd : (load 0 7 74 : Code).exec u=some v := read_exec read0 slots.first
  have bind : (putField 0 8 74 : Code).exec v=some w := putField_exec read0 eU
  have wr : (putField 0 7 76 : Code).exec w=some t := by
    have go := putField_exec (s:=w) (b:=0) (v:=76) (f:=7) read0 eW
    have z : w.reg 76=row 7 := (keep 76 (by decide) (by decide)).trans rfl
    simpa only [z,t] using go
  have exec : moveOwnerWord.exec u=some t := by simp only [moveOwnerWord,Script.exec,rd,Option.bind_some,bind,wr]
  have nl0 : l∉s.heap.keys := fl
  have nrl : r∉insert l s.heap.keys := fun m => (Finset.mem_insert.mp m).elim ne.symm fr
  have sz : u.size=s.size+2 := by
    change u.heap.keys.card=s.heap.keys.card+2
    rw [state,pair.keys]
    change (insert r (insert l s.heap.keys)).card=s.heap.keys.card+2
    rw [Finset.card_insert_of_notMem nrl,Finset.card_insert_of_notMem nl0]
  have tk : t.heap.keys=u.heap.keys := by
    change (setField (setField u.heap e 8 (.ptr l)) e 7 (row 7)).keys=u.heap.keys
    rw [set_keys,set_keys]
  have held (i f) (off : i≠e ∨ f≠8) (diff : i≠e ∨ f≠7) : read t.heap i f=read u.heap i f :=
    (read_set_other _ _ _ _ _ _ diff).trans (read_set_other _ _ _ _ _ _ off)
  have nl : l≠e := fun eq => fl (eq ▸ live)
  have nr : r≠e := fun eq => fr (eq ▸ live)
  have call := Routine.seq_runs 5 (saveOwnerWord.sound 5 save).1 (Routine.seq_runs 5 alloc (moveOwnerWord.sound 5 exec).1)
  refine ⟨t,l,r,call.mono (by decide) (by change max s.size (max (s.size+2) u.size)≤_;rw [sz];omega),⟨?_,?_,?_,ne⟩,fl,fr,?_,?_,(congrArg Finset.card tk).trans sz,?_,?_⟩
  · exact (read_set_other _ _ _ _ _ _ (.inr (by decide : (8 : Fin 9)≠7))).trans (by simp [w,set_read eV])
  · exact (held l 3 (.inl nl) (.inl nl)).trans slots.second
  · exact tk ▸ Retained.read_live (br 8)
  · exact (held l 8 (.inl nl) (.inl nl)).trans (bl 8 (by decide))
  · exact (held r 8 (.inl nr) (.inl nr)).trans (br 8)
  · intro i m f off
    by_cases special : i=e ∧ f=7
    · obtain ⟨rfl,rfl⟩ := special
      exact (show read t.heap i 7=some (row 7) by simp [t,set_read eW]).trans orig.symm
    · have diff : i≠e ∨ f≠7 := by tauto
      exact (held i f off diff).trans (state ▸ pair.read_old fresh m f diff)
  · intro j no
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
    exact (Function.update_of_ne no.2.2.1 ..).trans ((keep j no.1 no.2.1).trans (Function.update_of_ne no.2.2.2 ..))

def getOwner (side : Bool) (key dest : Reg) : Code :=
  if side then .seq (load key 8 dest) (load dest 3 dest) else load key 8 dest

theorem owner_read (side : Bool) (s : Mem) (p : OwnerPair) (stored : p.Stored s.heap) (key dest : Reg) (ptr : s.reg key=.ptr p.publicId) :
    (getOwner side key dest).exec s=some (s.put dest (.ptr (p.cell side))) := by
  cases side
  · exact read_exec ptr stored.root
  · let u := s.put dest (.ptr p.first)
    have get : (load key 8 dest : Code).exec s=some u := read_exec ptr stored.root
    have last : (load dest 3 dest : Code).exec u=some (u.put dest (.ptr p.second)) := read_exec (by simp [u,Store.put]) stored.second
    simp only [getOwner,ite_true,Script.exec,get,Option.bind_some,last,OwnerPair.cell]
    simp [u,Store.put,Function.update_idem]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
