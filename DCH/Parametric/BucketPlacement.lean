module

public import DCH.Parametric.BucketRoute
import Mathlib.Tactic

/-! Native placement, erase and relocation read their destination and
coordinates from permanent records. Their mathematical states are the
ordinary bootstrap bucket transitions. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Parametric Incidence
open Registry.Native (Directory Lane)
open ResidentFleet (Slot)
open Incremental.ResidentBase (legal)
open scoped Classical

theorem place_runs (s : Mem) {hp : VerticalHeap H cost} {c e D page point db m i}
    (old : Joint c e D page point s.heap db.links m) (align : Aligned c page m db)
    (valid : Valid hp point db) (line : Ref.line i∈c.nodes.live) (dest : Option ℕ) (room : Registry.Native.Room c dest)
    (fresh : db.links.actual.owner i=none) (unique : UniqueAt point db i)
    (ptr : s.reg 0=.ptr (c.nodes.address (.line i))) (owner : s.reg 1=Registry.Native.page c dest) :
    ∃t b k,(route false).Runs s t k (s.size+roomPeak m page dest) ∧
      Transition c e D page point s.heap t.heap m b (BucketMemory.place hp point db i dest).ret ∧
      k+ResidentFleet.assets D b≤ResidentFleet.assets D m+roomCost m page false dest+183 := by
  obtain ⟨t,b,k,run,z,charge⟩ := route_runs s old align valid line false dest room (fun u _ => absent valid fresh unique u) ptr owner
  refine ⟨t,b,k,run,?_,charge⟩
  cases dest <;> exact z

def lookupRoute (k : Lane) (erase : Bool) : Routine 39 6 := .seq 38 (ownerRead k) (route erase)

theorem lookupRoute_runs (s : Mem) {hp : VerticalHeap H cost} {c e D page point db m i}
    (old : Joint c e D page point s.heap db.links m) (align : Aligned c page m db)
    (valid : Valid hp point db) (line : Ref.line i∈c.nodes.live) (lane : Lane) (erase : Bool)
    (ok : ∀u,(lane.get db.links).owner i=some u → legal erase (point i) (contents db u))
    (ptr : s.reg 0=.ptr (c.nodes.address (.line i))) :
    let d := (lane.get db.links).owner i
    ∃t b k,(lookupRoute lane erase).Runs s t k (s.size+roomPeak m page d) ∧
      Transition c e D page point s.heap t.heap m b (routed hp point db erase i d) ∧
      k+ResidentFleet.assets D b≤ResidentFleet.assets D m+roomCost m page erase d+198 := by
  obtain ⟨a,read_,heap,reg,dest⟩ := ownerRead_runs s old.registry line lane ptr
  obtain ⟨t,b,k,run,z,charge⟩ := route_runs a (heap ▸ old) align valid line erase _ (old.registry.room lane i) ok (reg.trans ptr) dest
  have full := Routine.seq_runs 38 read_ run
  have size : a.size=s.size := congrArg (fun h => h.keys.card) heap
  exact ⟨t,b,k+15,full.mono (by omega) (by rw [size];omega),heap ▸ z,by omega⟩

theorem erase_runs (s : Mem) {hp : VerticalHeap H cost} {c e D page point db m i}
    (old : Joint c e D page point s.heap db.links m) (align : Aligned c page m db)
    (valid : Valid hp point db) (line : Ref.line i∈c.nodes.live) (ptr : s.reg 0=.ptr (c.nodes.address (.line i))) :
    let d := db.links.actual.owner i
    ∃t b k,(lookupRoute .actual true).Runs s t k (s.size+roomPeak m page d) ∧
      Transition c e D page point s.heap t.heap m b (BucketMemory.erase hp point db i).ret ∧
      k+ResidentFleet.assets D b≤ResidentFleet.assets D m+roomCost m page true d+198 := by
  obtain ⟨t,b,k,run,z,work⟩ := lookupRoute_runs s old align valid line .actual true
    (fun u own => (valid.2.2 _ u).mpr ⟨i,own,rfl⟩) ptr
  refine ⟨t,b,k,run,?_,work⟩
  change Transition _ _ _ _ _ _ _ _ _ (routed hp point db true i (db.links.actual.owner i)) at z
  cases own : db.links.actual.owner i with
  | none => simpa [own,routed,BucketMemory.erase] using z
  | some u => simpa [own,routed,editState_erase hp point db i u own] using z

theorem relocate_runs (s : Mem) {hp : VerticalHeap H cost} {c e D page point db m i}
    (old : Joint c e D page point s.heap db.links m) (align : Aligned c page m db)
    (valid : Valid hp point db) (line : Ref.line i∈c.nodes.live) (fresh : db.links.actual.owner i=none)
    (unique : UniqueAt point db i) (ptr : s.reg 0=.ptr (c.nodes.address (.line i))) :
    let d := db.links.canonical.owner i
    ∃t b k,(lookupRoute .canonical false).Runs s t k (s.size+roomPeak m page d) ∧
      Transition c e D page point s.heap t.heap m b (BucketMemory.place hp point db i d).ret ∧
      k+ResidentFleet.assets D b≤ResidentFleet.assets D m+roomCost m page false d+198 := by
  obtain ⟨t,b,k,run,z,work⟩ := lookupRoute_runs s old align valid line .canonical false
    (fun u _ => absent valid fresh unique u) ptr
  refine ⟨t,b,k,run,?_,work⟩
  change Transition _ _ _ _ _ _ _ _ _ (routed hp point db false i (db.links.canonical.owner i)) at z
  cases own : db.links.canonical.owner i <;> simpa [own,routed,BucketMemory.place,editState,ownerAfter] using z

end DCH.IntervalTree.BucketMemory.Native
