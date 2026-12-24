module

public import DCH.Merger.Machine.ReplaceStartFingers

/-! Allocate the ray directory, initialize its four independent
search fingers, and connect it to the existing source header. -/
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


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Startup


variable {h : Storage} {xs : Bool → List Cell} {root dir : ℕ}

namespace Tips

abbrev fresh (h : Storage) := EventPacket.fresh h
def blank (h : Storage) := h.insert (fresh h) (fun _ => Word.nil)

def setup (root : ℕ) (xs : Bool → List Cell) (h : Storage) : TimeM ℕ Storage := do
  TimeM.tick 1
  let table ← seed (fresh h) xs allRays (blank h)
  TimeM.tick 1
  pure (setField table root 0 (.ptr (fresh h)))

def installed (root : ℕ) (xs : Bool → List Cell) (h : Storage) :=
  (setup root xs h).ret

theorem setup_eq (root : ℕ) (xs : Bool → List Cell) (h : Storage) :
    installed root xs h=setField (repaint (fresh h) xs allRays (blank h)) root 0 (.ptr (fresh h)) ∧
    (setup root xs h).time≤12*((xs false).length+(xs true).length)+34 := by
  have spec := seed_spec (fresh h) xs allRays (blank h)
  simp only [installed,setup,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_pure,TimeM.time_tick,spec.1]
  have cost := spec.2
  simp only [allRays,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cost
  unfold allRays
  exact ⟨trivial,by omega⟩

theorem keys (root : ℕ) (xs : Bool → List Cell) (h : Storage) :
    (installed root xs h).keys=insert (fresh h) h.keys := by
  rw [(setup_eq root xs h).1,set_keys,repaint_keys,blank,insertKeys]

theorem preserve (root : ℕ) (xs : Bool → List Cell) (h : Storage) (live : root∈h.keys)
    (j : ℕ) (f : Fin 9) (old : j∈h.keys) (away : j≠root ∨ f≠0) :
    read (installed root xs h) j f=read h j f := by
  have before : root∈(repaint (fresh h) xs allRays (blank h)).keys := by
    rw [repaint_keys,blank,insertKeys]
    exact Finset.mem_insert_of_mem live
  have ne : j≠fresh h := fun eq => (show fresh h∉h.keys from EventPacket.absent h) (eq ▸ old)
  rw [(setup_eq root xs h).1,set_read before,ite_eq_right (show ¬(j=root ∧ f=0) from
    fun both => away.elim (fun no => no both.1) (fun no => no both.2))]
  unfold FingerTree.Code.read
  rw [repaint_frame _ _ _ _ _ ne,blank,Finmap.lookup_insert_of_ne _ ne]

theorem parent (xs : Bool → List Cell) (live : root∈h.keys) :
    read (installed root xs h) root 0=some (.ptr (fresh h)) := by
  have before : root∈(repaint (fresh h) xs allRays (blank h)).keys := by
    rw [repaint_keys,blank,insertKeys]
    exact Finset.mem_insert_of_mem live
  rw [(setup_eq root xs h).1,set_read before,ite_eq_left (And.intro rfl rfl)]

private theorem freeFields (i j : Ray) : addressField i ≠ rayField j := by
  cases i with | mk a b =>
    cases j with | mk c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem spare (dir : ℕ) (xs : Bool → List Cell) (is : List Ray) (h : Storage)
    (live : dir∈h.keys) (i : Ray) :
    read (repaint dir xs is h) dir (addressField i)=read h dir (addressField i) := by
  induction is generalizing h with
  | nil => rfl
  | cons j is ih =>
    rw [repaint,ih _ (by rwa [set_keys]),set_read live,
      ite_eq_right (show ¬(dir=dir ∧ addressField i=rayField j) from fun h => freeFields _ _ h.2)]

theorem contents (xs : Bool → List Cell) (live : root∈h.keys) :
    RayScan.Directory (installed root xs h) (fresh h) xs ∧
    RayScan.Table (installed root xs h) (fresh h) (fun _ => none) := by
  have make : fresh h∈(blank h).keys := by rw [blank,insertKeys]; exact Finset.mem_insert_self ..
  have before : root∈(repaint (fresh h) xs allRays (blank h)).keys := by
    rw [repaint_keys,blank,insertKeys]
    exact Finset.mem_insert_of_mem live
  have ne : fresh h≠root := fun e => (show fresh h∉h.keys from EventPacket.absent h) (e.symm ▸ live)
  have get (f : Fin 9) : read (installed root xs h) (fresh h) f=
      read (repaint (fresh h) xs allRays (blank h)) (fresh h) f := by
    rw [(setup_eq root xs h).1,set_read before,
      ite_eq_right (show ¬(fresh h=root ∧ f=0) from fun a => ne a.1)]
  constructor
  · intro i
    rw [get,repaint_slot _ _ _ _ make,ite_eq_left (show i∈allRays by
      rcases i with ⟨a,b⟩; cases a <;> cases b <;> simp [allRays])]
  · intro i
    rw [get,spare _ _ _ _ make]
    simp [FingerTree.Code.read,blank,rowWord]

end Tips

end Startup

end DCH.Merger.Physical.PaperReplace
