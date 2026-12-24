module

public import DCH.Unified.Merger.PhysMergerImpl.Shared
public import DCH.Unified.Merger.PhysMergerImpl.Membership
public import DCH.Unified.Merger.PhysMergerImpl.Stable
public import DCH.Unified.Merger.PhysMergerImpl.Exclusive
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

open MergerReplaceCycle hiding regs C

def changeSource (side : Bool) : Routine regs 10 :=
  .seq 8 (Membership.routine (!side))
    (ifEq 4 8 ((Splice.fromLocator side).bank 64) ((Shared.prefixCode side).bank 64))

def ChangedSource (d : Directory) (I : Inputs) (loc : LocatorTable)
    (side : Bool) (p : Point) (L : List Point) (h f : Rows 10) (t : Store regs 10) :=
  let v := t.base (R:=16) (K:=64)
  ((p ∈ I.side (!side) ∧ Shared.Spliced d I loc side p L h f v) ∨
     (p ∉ I.side (!side) ∧ ∃ c : Splice.Cut, ∃ g xs,
       c.victim = loc.locate p ∧ c.Stored h ∧ Splice.Result d side L c h f g xs v ∧
       (g ∪ c.after h xs).keys.card + 2 = h.keys.card + 2*L.length ∧
       ∀ q ∈ I.visible, q ≠ p → ∃ r, (g ∪ c.after h xs).lookup (loc.locate q) = some r ∧
         r 0 = .ptr (d.base q)))

variable {d d' : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {side : Bool} {p : Point} {L : List Point} {s : Store regs 10}
    {h f : Rows 10} {ads : List ℕ}

theorem changeSource_runs (initial : Resident d' dir I loc phi h) (edit : LegalReplace I side p L)
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (stored : DirStored10 d' f (I.points ∪ L.toFinset))
    (root : s.reg 9 = .ptr dir) (atp : s.reg 0 = .ptr (loc.locate p))
    (pkt : Packet10 d' f (s.reg 1) L ads) :
    ∃ t, (changeSource side).Runs s t (15*(I.left.length+I.right.length)+46*L.length+107)
        (s.size+2*L.length) ∧ t.reg 9 = .ptr dir ∧ ChangedSource d' I loc side p L h f t := by
  obtain ⟨v,scan,hv,x,y,z,test⟩ :=
    Source.membership_runs (!side) initial edit.exposed heap root atp
  have sv := scan.output_size
  have inside : (I.side (!side)).length ≤ I.left.length+I.right.length := by
    cases side <;> simp [Inputs.side]
  have inp : Packet10 d' f (v.reg 1) L ads := by rw [y];exact pkt
  have start := hv.trans heap
  let ext := v.extra (R:=16) (K:=64)
  have low (w : Mem) (i : Fin 16) : (w.extend ext).reg (Fin.castAdd 64 i) = w.reg i := by
    simp [Store.extend]
  by_cases shared : p ∈ I.side (!side)
  · obtain ⟨w,run,dir',post⟩ := Source.prefixCode_runs (s:=v.base (R:=16) (K:=64))
      initial edit shared start sep stored (z.trans root) (x.trans atp) inp
    have bank := (Shared.prefixCode side).bank_runs ext run
    unfold ext at bank
    rw [Store.extend_base] at bank
    have exec := ifEq_false (P:=(Splice.fromLocator side).bank 64)
      (show v.reg 4 ≠ v.reg 8 from fun e => test.mp e shared) bank
    have all := Routine.seq_runs 8 scan exec
    refine ⟨w.extend ext,all.mono (by omega) ?_,(low w 9).trans dir',.inl ⟨shared,?_⟩⟩
    · change max s.size (max v.size (v.size+2*L.length)) ≤ _
      omega
    rw [Store.base_extend]
    exact post
  obtain ⟨w,c,g,xs,run,dir',atc,data,res⟩ :=
    Source.fromLocator_runs (s:=v.base (R:=16) (K:=64)) initial edit shared start sep stored
      (z.trans root) (x.trans atp) inp
  have bank := (Splice.fromLocator side).bank_runs ext run
  unfold ext at bank
  rw [Store.extend_base] at bank
  have exec := ifEq_true (Q:=(Shared.prefixCode side).bank 64) (test.mpr shared) bank
  have all := Routine.seq_runs 8 scan exec
  refine ⟨w.extend ext,all.mono (by omega) ?_,(low w 9).trans dir',.inr
      ⟨shared,c,g,xs,atc,data,?_,res.size data,
        fun _ mq diff => Source.stable initial edit.exposed atc data res mq diff⟩⟩
  · change max s.size (max v.size (v.size+2*L.length)) ≤ _
    omega
  rw [Store.base_extend]
  exact res

end DCH.Unified.Merger.PhysMergerImpl
