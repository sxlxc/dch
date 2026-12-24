module

public import DCH.Parametric.BucketDrain
import Mathlib.Tactic

/-! The immutable incidence packet is a temporary part of the caller's
heap. It stays outside both the registry and all live resident charts. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Parametric Incidence Merger.Physical.BridgeCode
open Registry.Native (Directory Entry front names Cells Packet)
open scoped Classical

def snapshotFrom (lane : Registry.Native.Lane) := Routine.seq 42 ((Registry.Native.enumerate lane).bank 31) ((assign (.copy 4 39) : FullCode).code 42)

structure SnapshotOf (lane : Registry.Native.Lane) (h k : Rows 6) (c : Directory) (e : Registry.Native.Extra) (D : Finset ℕ)
    (page : ℕ→ℕ) (point : ℕ→Point) (l : Registry.State) (m : ℕ→ResidentFleet.Slot) (entries : List Entry) (u : ℕ) : Prop where
  packet : Packet c h k entries
  joint : Joint c e D page point k l m
  order : entries.map Entry.site=(Incidence.enumerate (lane.get l) u).ret.map Ref.line
  live : ∀i∈(Incidence.enumerate (lane.get l) u).ret,Ref.line i∈c.nodes.live
  free : Disjoint (names entries) (area c D m)
  size : k.keys.card=h.keys.card+(Incidence.enumerate (lane.get l) u).ret.length

theorem snapshotFrom_runs (lane : Registry.Native.Lane) (s : Full) {c e D page point l m u} (old : Joint c e D page point s.heap l m)
    (head : Ref.head u∈c.nodes.live) (ptr : s.reg 0=.ptr (c.nodes.address (.head u))) :
    let n := (Incidence.enumerate (lane.get l) u).ret.length
    ∃t entries,(snapshotFrom lane).Runs s t (14+17*n) (s.size+n) ∧ SnapshotOf lane s.heap t.heap c e D page point l m entries u ∧
      t.reg 0=s.reg 0 ∧ t.reg 39=front entries ∧ ∀j : Fin 45,14≤j.val → j≠39 → t.reg j=s.reg j := by
  obtain ⟨book,rep,scope⟩ := old.registry.books lane
  have order : (Incidence.enumerate (lane.get l) u).ret=book u := (Incidence.enumerate_ok rep u).1
  obtain ⟨v,xs,run,packet,seq_,root,port⟩ := Registry.Native.enumerate_runs (s.base (K:=31)) old.registry lane rep scope head ptr
  let b := v.extend (s.extra (K:=31))
  have lift := (Registry.Native.enumerate lane).bank_runs (s.extra (K:=31)) run
  rw [Store.extend_base] at lift
  have arg := ((assign (.copy 4 39) : FullCode).sound 42 (s:=b) (t:=b.put 39 (b.reg 4)) rfl).1
  have full := Routine.seq_runs 42 lift arg
  have kept := old.mono (fun i hi => packet.frame i (old.live hi))
  have free : Disjoint (names xs) (area c D m) := packet.outside.symm.mono_right old.live
  have len : xs.length=(book u).length := by simpa using congrArg List.length seq_
  have size : v.size=s.size+(book u).length := by
    change v.heap.keys.card=s.heap.keys.card+_
    rw [packet.keys,Finset.card_union_of_disjoint packet.outside,names,List.toFinset_card_of_nodup packet.unique,List.length_map,len];rfl
  refine ⟨_,xs,full.mono (by change (12+17*_)+1+1≤_;rw [order];omega)
    (by change max (s.size+(book u).length) v.size≤_;rw [size,order];omega),
    ⟨packet,kept,order ▸ seq_,fun i hi => (scope u i (order ▸ hi)).2,free,order ▸ size⟩,port,root,?_⟩
  intro j high ne;exact (Function.update_of_ne ne ..).trans (Incremental.NeighborPayload.bank_high (K:=31) s v j high)

abbrev snapshot := snapshotFrom .actual
abbrev Snapshot := SnapshotOf .actual

theorem snapshot_runs (s : Full) {c e D page point l m u} (old : Joint c e D page point s.heap l m)
    (head : Ref.head u∈c.nodes.live) (ptr : s.reg 0=.ptr (c.nodes.address (.head u))) :
    let n := (Incidence.enumerate l.actual u).ret.length
    ∃t entries,snapshot.Runs s t (14+17*n) (s.size+n) ∧ Snapshot s.heap t.heap c e D page point l m entries u ∧
      t.reg 0=s.reg 0 ∧ t.reg 39=front entries := by
  obtain ⟨t,xs,run,ok,arg,list,_⟩ := snapshotFrom_runs .actual s old head ptr
  exact ⟨t,xs,run,ok,arg,list⟩

end DCH.IntervalTree.BucketMemory.Native
