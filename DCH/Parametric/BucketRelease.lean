module

public import DCH.Parametric.BucketClear
import Mathlib.Tactic

/-! Release a temporary snapshot after edits. The native sweep drops
precisely the saved list and all edited resident and incidence rows survive. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Parametric Incidence Merger.Physical.BridgeCode
open Registry.Native (Directory Entry names front Packet)
open scoped Classical

def releaseArgs : FullCode := ops [.assignment (.copy 44 10),.assignment (.clear 13)]
def release : Routine 45 6 := .seq 42 (releaseArgs.code 42) ((Arena.sweepFrom 10 4 1).bank 31)

theorem snapshot_release (s : Full) {lane c e D page point l m u h copied xs b} {db : State H}
    (old : Joint c e D page point h l m) (snap : SnapshotOf lane h copied c e D page point l m xs u)
    (changed : Transition c e D page point copied s.heap m b db) (ptr : s.reg 44=front xs) :
    ∃t,release.Runs s t (6+4*xs.length) s.size ∧ Transition c e D page point h t.heap m b db := by
  have stable (j) (hj : j∈names xs) := changed.frame.rows j (snap.packet.body.live hj) (Finset.disjoint_left.mp snap.free hj)
  have away := (Walk.cells_move snap.packet.body snap.free changed.frame).2
  have packet := snap.packet.rebase stable
  let a := (s.put 10 (s.reg 44)).put 13 .nil
  have ev : releaseArgs.exec s=some a := by simp [releaseArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,a]
  obtain ⟨v,run,heap⟩ := packet.release (a.base (K:=31)) rfl ptr rfl
  let t := v.extend (a.extra (K:=31))
  have call := (Arena.sweepFrom 10 4 1).bank_runs (a.extra (K:=31)) run
  rw [Store.extend_base] at call
  have after_ (j) (hj : j∉names xs) : t.heap.lookup j=s.heap.lookup j := by
    change v.heap.lookup j=_;rw [heap,Arena.clearedRows_lookup];exact ite_eq_right (fun x => hj (List.mem_toFinset.mpr x))
  have first (j) (hj : j∈h.keys) := snap.packet.frame j hj
  have keys : t.heap.keys\area c D b=h.keys\area c D m := by
    change v.heap.keys\_=_
    rw [heap,Arena.clearedRows_keys]
    ext i
    have eq := Finset.ext_iff.mp changed.frame.keys i
    rw [snap.packet.keys] at eq
    have dis (hi : i∈h.keys) := Finset.disjoint_left.mp snap.packet.outside hi
    change (i∈(s.heap.keys\names xs)\area c D b)↔_
    simp only [Finset.mem_sdiff,Finset.mem_union] at *;tauto
  have inFleet (j) (hj : j∈D) (r) (hr : r∈(m j).region j) : r∈area c D m :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,hj,hr⟩)
  have inFleet' (j) (hj : j∈D) (r) (hr : r∈(b j).region j) : r∈area c D b :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,hj,hr⟩)
  refine ⟨t,(Routine.seq_runs 42 (releaseArgs.sound 42 ev).1 call).mono (by change 4+1+(4*xs.length+1)≤_;omega) (max_self _).le,
    changed.joint.mono (fun j hj => after_ j (Finset.disjoint_right.mp away hj)),changed.aligned,⟨keys,?_⟩,
    changed.headers,?_,?_,changed.dormant,?_⟩
  · intro j hj free
    have miss := Finset.disjoint_left.mp snap.packet.outside hj
    exact (after_ _ miss).trans ((changed.frame.rows _ (snap.packet.keys ▸ Finset.mem_union_left _ hj) free).trans (first _ hj))
  · intro j hj
    exact (after_ _ (Finset.disjoint_right.mp away (inFleet' _ hj _ (Finset.mem_insert_self ..)))).trans
      ((changed.pages _ hj).trans (first _ (old.live (inFleet _ hj _ (Finset.mem_insert_self ..)))))
  · intro j hj
    have outMem := inFleet' j hj (b j).header (by simp [ResidentFleet.Slot.region,SecondaryHeader.names])
    rw [changed.headers] at outMem
    have inMem := old.live (inFleet j hj (m j).header (by simp [ResidentFleet.Slot.region,SecondaryHeader.names]))
    rw [after_ _ (Finset.disjoint_right.mp away outMem),←first _ inMem]
    exact changed.extents j hj
  · intro r hr
    have active : c.nodes.address r∈storage c := loc_mem c hr none
    exact (after_ _ (Finset.disjoint_right.mp away (Finset.mem_union_right _ active))).trans
      ((changed.descriptors _ hr).trans (first _ (storage_live old.registry active)))

theorem Snapshot.overhead_eq {h k c e D page point l m xs u} (v : Snapshot h k c e D page point l m xs u) :
    overhead k c D m=overhead h c D m+xs.length := by
  have eq : k.keys\area c D m=(h.keys\area c D m)∪names xs := by
    ext i
    have away (hi : i∈names xs) := Finset.disjoint_left.mp v.free hi
    rw [v.packet.keys];simp only [Finset.mem_sdiff,Finset.mem_union];tauto
  have sep : Disjoint (h.keys\area c D m) (names xs) := v.packet.outside.mono_left Finset.sdiff_subset
  unfold overhead
  rw [eq,Finset.card_union_of_disjoint sep,names,List.toFinset_card_of_nodup v.packet.unique,List.length_map]
  omega

end DCH.IntervalTree.BucketMemory.Native
