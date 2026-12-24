module
public import DCH.Unified.Merger.SplitterFast.Copy
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

open Splitter.Full (Side pivot protect overlay protect_runs Flipped flipHeap flip_runs flipStep preserve
  insertFee weighted scaled Output cutPorts cutEnd shape)

def shiftCell : Code := Routine.seq 27 (takeCell.toRoutine 27) growRight

theorem readCell {s : Mem} {xs ys : List Item} {p : ℕ} {h f g : Rows}
    {i : Item} {row : Record} (a : Ready s xs p h (g.insert i.addr row))
    (cursor : s.reg 31 = .ptr i.addr) (fresh : i.addr ∉ g)
    (key : row lowField = .scalar i.key) (pay : row payloadField = i.payload)
    (next : row nextField = firstPtr ys) (tail : Packet f ys g) :
    ∃ u, (takeCell.toRoutine 27).Runs s u 9 s.size ∧ Ready u xs p h g ∧
      u.reg 2 = .scalar i.key ∧ u.reg 3 = i.payload ∧ u.reg 31 = firstPtr ys ∧ u.reg 30 = s.reg 30 ∧
      g.keys.card = f.keys.card + ys.length := by
  have away : i.addr ∉ h := fun m => a.disj _ m (Finmap.mem_insert.mpr (.inl rfl))
  have lk : s.heap.lookup i.addr = some row := by
    rw [a.heap,Finmap.lookup_union_right away,Finmap.lookup_insert]
  have hh : s.heap.erase i.addr = h ∪ g := by
    rw [a.heap]
    apply Finmap.ext_lookup
    intro j
    by_cases eq : j = i.addr
    · subst j
      rw [Finmap.lookup_union_right away,Finmap.lookup_eq_none.mpr fresh]
      simp
    rw [Finmap.lookup_erase_ne eq]
    by_cases m : j ∈ h
    · rw [Finmap.lookup_union_left m,Finmap.lookup_union_left m]
    rw [Finmap.lookup_union_right m,Finmap.lookup_union_right m,Finmap.lookup_insert_of_ne _ eq]
  let z := (((s.put 2 (.scalar i.key)).put 3 i.payload).put 4 (firstPtr ys)).put 31 (firstPtr ys)
  let u : Mem := ⟨z.reg,h ∪ g⟩
  have run : takeCell.exec s = some u := by
    simp +decide [takeCell,Step.seqList,Step.exec,Store.put,cursor,lk,key,pay,next,
      Finmap.mem_of_lookup_eq_some lk,hh,u,z]
  refine ⟨u,(Step.sound _ _ run).1,?_,?_,?_,?_,?_,tail.card⟩
  · refine ⟨?_,rfl,fun j hj m => a.disj j hj (Finmap.mem_insert.mpr (.inr m)),?_,?_,?_,?_⟩ <;>
      simp +decide [u,z,Store.put,a.shape,a.left,a.right,a.null,a.unit]
  all_goals simp +decide [u,z,Store.put]

theorem shiftCell_runs {s : Mem} {xs ys : List Item} {i : Item} {p : ℕ} {h f g : Rows}
    (a : Ready s xs p h g) (packet : Packet f (i::ys) g)
    (cursor : s.reg 31 = .ptr i.addr) (ord : ∀ x ∈ xs, x.key < i.key) :
    ∃ t b q h' g' w, shiftCell.Runs s t w (f.keys.card+ys.length+2*(xs.length+1)+1) ∧
      Ready t (xs ++ [⟨b,i.key,i.payload⟩]) q h' g' ∧
      Packet f ys g' ∧ t.reg 31 = firstPtr ys ∧ t.reg 30 = s.reg 30 ∧
      w + C_pot_ins*q ≤ C_pot_ins*p + extendCost+10 := by
  have sz := a.size_le
  rw [packet.card,List.length_cons] at sz
  cases packet with
  | cons tail fresh key pay next =>
    obtain ⟨u,read,rep,k,v,n,stable,card⟩ := readCell a cursor fresh key pay next tail
    obtain ⟨t,b,q,h',w,run,rep',keep,cost⟩ := growRight_runs rep k v ord
    exact ⟨t,b,q,h',_,9+1+w,(Routine.seq_runs 27 read run).mono le_rfl (by rw [card];omega),
      rep',tail,keep.1.trans n,keep.2.trans stable,by omega⟩
