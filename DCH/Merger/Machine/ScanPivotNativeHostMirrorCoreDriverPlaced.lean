module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverSnap
import Mathlib.Tactic

/-! Install the cursor and restart record, framing all private splitter nodes. -/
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



structure Placed (h k : Storage) (node : ℕ) : Prop where
  live : node∈h.keys
  keep : h.keys⊆k.keys
  size : k.keys.card=h.keys.card+1
  frame : ∀i∈h.keys,∀f,i≠node ∨ (f≠1 ∧ f≠6 ∧ f≠7 ∧ f≠8) → read k i f=read h i f
  away : ∀i,read k node 8=some (.ptr i) → i∉h.keys

theorem Placed.privateRows (v : Placed h k node) (m : node∈base) : Frame base h k := by
  intro i hit off f w r
  rw [v.frame i hit f (.inl (fun e => off (e.symm ▸ m)))]
  exact r

def putStation : Routine R F := .seq 5 (archive.code 5) snapshot

theorem putStation_runs (arg : s.reg 136=.ptr node) (live : node∈s.heap.keys)
    (head : s.reg 133=root) (low : s.reg 139=encode ix.finger.base) (body : s.reg 140=cursor)
    (count : s.reg 132=.scalar n) :
    ∃t,putStation.Runs s t 15 (s.size+1) ∧ Placed s.heap t.heap node ∧
      Slot t.heap node ix root cursor ∧ Snapshot t.heap node (s.reg 148) (s.reg 149) n ∧
      ∀i : Reg,i≠183 → t.reg i=s.reg i := by
  obtain ⟨u,save,regs,st,slot⟩ := archive_exec arg live head low body
  have here : node∈u.heap.keys := st.keys ▸ live
  obtain ⟨t,push,added,snap,keep⟩ := snapshot_runs (regs ▸ arg) here (regs ▸ count)
  have eq : u.size=s.size := congrArg Finset.card st.keys
  have run := Routine.seq_runs 5 save push
  rw [regs] at snap
  refine ⟨t,run.mono (by decide) (by rw [eq];omega),
    ⟨live,st.keys ▸ added.keep,added.size.trans (congrArg Nat.succ eq),?_,st.keys ▸ added.away⟩,
    ⟨(added.frame _ here _ (.inr (by decide))).trans slot.start,
      (added.frame _ here _ (.inr (by decide))).trans slot.base,
      (added.frame _ here _ (.inr (by decide))).trans slot.body⟩,
    snap,fun i off => (keep i off).trans (congrFun regs _)⟩
  intro i hit f skip
  exact (added.frame _ (st.keys ▸ hit) _ (by tauto)).trans (st.same _ _ (by tauto))

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
