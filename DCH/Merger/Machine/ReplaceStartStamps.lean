module

public import DCH.Merger.Machine.ReplaceStartBridges

/-! Bulk field-eight writes shared by public event links and site
directory links. The stream contains the destination record address
and its owner, each already resolved. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup

open Source
open Source.Layout (Crossing)
open Reclaim (Keeps)
namespace Catalog
variable {I : Inputs} {d g : Bool} {h k b : Storage} {i j : ℕ} {ids : List ℕ} {u : Layout}
  {addr : Tagged→ℕ} {cs : List Crossing} {c : Crossing} {q : Point} {dir : ℕ}

theorem retained (a : Allocated h k ids) (m : i∈h.keys) : Keeps h k i := by
  obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp m))
  exact (a.lookup lk).trans lk.symm

def link (h : Storage) : Stamps → TimeM ℕ Storage
  | [] => do TimeM.tick 1; pure h
  | (v,i)::xs => do
    TimeM.tick 6
    link (setField h i 8 (.ptr v)) xs

theorem link_time (h : Storage) (xs : Stamps) : (link h xs).time=6*xs.length+1 := by
  induction xs generalizing h with
  | nil => rfl
  | cons p xs ih =>
    rw [link]
    simp only [TimeM.time_bind,TimeM.time_tick,List.length_cons,ih]
    omega

theorem link_spec (h : Storage) (xs : Stamps)
    (live : ∀i∈xs.map Prod.snd,i∈h.keys) (unique : (xs.map Prod.snd).Nodup) :
    EqualityIndex.Stamped h (link h xs).ret xs := by
  induction xs generalizing h with
  | nil => exact ⟨rfl,fun _ _ m => (by cases m),fun _ _ _ => rfl⟩
  | cons p xs ih =>
    obtain ⟨v,i⟩ := p
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp unique
    have first := live i List.mem_cons_self
    let k := setField h i 8 (.ptr v)
    have keys : k.keys=h.keys := set_keys ..
    have later := ih k (fun j m => keys ▸ live _ (.tail _ m)) uniq
    change EqualityIndex.Stamped h (link k xs).ret ((v,i)::xs)
    refine ⟨later.1.trans keys,?_,?_⟩
    · intro x y m
      rcases List.mem_cons.mp m with e|m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        rw [later.2.2 _ _ (.inl fresh)]
        simp [k,set_read first]
      · exact later.2.1 x y m
    · intro j f off
      rw [later.2.2 j f (off.imp_left (fun no m => no (.tail _ m)))]
      rw [show k=setField h i 8 (.ptr v) from rfl,set_read first]
      split
      · next eq => exact ((off.elim (fun no => no (List.mem_cons.mpr (.inl eq.1))) (fun ne => ne eq.2))).elim
      · rfl

theorem untouched {xs : Stamps} (w : EqualityIndex.Stamped h k xs) (m : i∉xs.map Prod.snd) :
    Keeps h k i := Layout.keeps_of_reads (fun f => w.2.2 i f (.inl m))

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
