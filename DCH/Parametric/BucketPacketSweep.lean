module

public import DCH.Parametric.BucketReclassify
import Mathlib.Tactic

/-! A canonical scan changes only incidence rows and allocates only its
snapshot. Sweeping it recovers an exact frame outside the incidence lanes. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Parametric Incidence Merger.Physical.BridgeCode
open Registry.Native (Directory Entry names front Packet)
open scoped Classical

theorem release_packet (s : Full) {c base xs} (old : Packet c base s.heap xs) (ptr : s.reg 44=front xs) :
    ∃t,release.Runs s t (6+4*xs.length) s.size ∧ t.heap=base ∧ t.reg 20=s.reg 20 := by
  let a := (s.put 10 (s.reg 44)).put 13 .nil
  have enter : releaseArgs.exec s=some a := by simp [releaseArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,a]
  obtain ⟨v,run,heap⟩ := old.release (a.base (K:=31)) rfl ptr rfl
  have lift := (Arena.sweepFrom 10 4 1).bank_runs (a.extra (K:=31)) run
  rw [Store.extend_base] at lift
  exact ⟨_,(Routine.seq_runs 42 (releaseArgs.sound 42 enter).1 lift).mono (by change 4+1+(4*xs.length+1)≤_;omega) (max_self _).le,
    heap,(Incremental.NeighborPayload.bank_high (K:=31) a v 20 (by decide)).trans rfl⟩

theorem swept_links {lane h copied c e D page point l m xs u k l'} (snap : SnapshotOf lane h copied c e D page point l m xs u)
    (changed : LinksChange c e copied k l') :
    let final_ := Arena.clearedRows k (xs.map Entry.address)
    Packet c final_ k xs ∧ LinksChange c e h final_ l' := by
  let final_ := Arena.clearedRows k (xs.map Entry.address)
  have free : Disjoint (names xs) c.areaAll := snap.free.mono_right (fun _ hi => Finset.mem_union_right _ (Finset.mem_union_right _ hi))
  have stable (j) (hj : j∈names xs) := changed.same j (Finset.disjoint_left.mp free hj)
  have packet := snap.packet.rebase stable
  have keys : final_.keys=h.keys := by
    change (Arena.clearedRows _ _).keys=_
    rw [Arena.clearedRows_keys,changed.keys,snap.packet.keys]
    change (h.keys∪names xs)\names xs=_
    ext i
    have miss (hi : i∈h.keys) := Finset.disjoint_left.mp snap.packet.outside hi
    simp only [Finset.mem_union,Finset.mem_sdiff];tauto
  have same (j) (hj : j∉c.areaAll) : final_.lookup j=h.lookup j := by
    by_cases live : j∈h.keys
    · have no := Finset.disjoint_left.mp snap.packet.outside live
      exact (packet.frame j (keys ▸ live)).symm.trans ((changed.same j hj).trans (snap.packet.frame _ live))
    · have absent : j∉final_.keys := keys ▸ live
      exact (Finmap.lookup_eq_none.mpr (fun x => absent (Finmap.mem_keys.mpr x))).trans
        (Finmap.lookup_eq_none.mpr (fun x => live (Finmap.mem_keys.mpr x))).symm
  have row {i} (hi : i∈storage c) : final_.lookup i=k.lookup i := by
    have no := Finset.disjoint_right.mp snap.free (Finset.mem_union_right _ hi)
    change (Arena.clearedRows _ _).lookup i=_
    rw [Arena.clearedRows_lookup];exact ite_eq_right (fun x => no (List.mem_toFinset.mpr x))
  exact ⟨packet,changed.registry.mono (fun f r hr => row (loc_mem c hr f)),changed.closed,keys,same⟩

end DCH.IntervalTree.BucketMemory.Native
