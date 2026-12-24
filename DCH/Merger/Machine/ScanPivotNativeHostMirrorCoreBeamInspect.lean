module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamLinks
import Mathlib.Tactic

/-! One iteration at an actual clipped edge. The stopping condition is exactly the hit decision of the reference array shot. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}
open Shadow EqualityIndex
variable {adj : Option Point} {right : Bool}
variable {X : Finset Point} {row : SiteInput X} {node i j : ℕ}
variable {L : List Point} {loc : Point→ℕ} {idx : ℕ} {cur : EdgeCursor L} {h : Storage}
variable {dir : Bool}

structure Frame (s t : Mem) : Prop where
  heap : t.heap=s.heap
  regs : ∀j : Reg,j.val<143 ∨ j=144 ∨ j=147 ∨ j=148 ∨ j=149 → t.reg j=s.reg j

theorem Frame.trans (a : Frame s t) (b : Frame t w) : Frame s w :=
  ⟨b.heap.trans a.heap,fun j m => (b.regs j m).trans (a.regs j m)⟩

theorem Frame.retains (frame : Frame s t) (input : Input s node) : Input t node :=
  ⟨(frame.regs _ (by decide)).trans input.nil_,(frame.regs _ (by decide)).trans input.zero,
   (frame.regs _ (by decide)).trans input.source⟩

def inspect (dir : Bool) : Code := .seq nextColumn (intersect dir)

def responds (t : Mem) (r : Probe) (e : Edge) : Option Point → Prop
  | none => t.reg 162=.scalar 0
  | some _ => t.reg 162=.scalar 1 ∧ ∃z,Nonempty (Output t z 159 160 161) ∧ e.On z ∧ r.On z

theorem evidence_responds {o} (ev : evidence r e o) (reply : Reply s o) :
    responds s r e (hit r (.edge e)) := by
  cases o with
  | none =>
    change hit r (.edge e)=none at ev
    rw [ev]
    exact reply
  | some a =>
    obtain ⟨z,at_,edge,ray⟩ := ev
    obtain ⟨p,hit_⟩ := hit_complete (f:=.edge e) ray edge
    rw [hit_]
    exact ⟨reply.1,z,⟨⟨a,at_,reply.2.1,reply.2.2.1,reply.2.2.2⟩⟩,edge,ray⟩

theorem inspect_exec (dir : Bool) (input : Input s node) (th : Thread s.heap L loc)
    (ordered : L.Pairwise fun a b => a.1<b.1)
    (stored : Direct.Junction.decode s.heap node=some (CandidateWindow.view row))
    (pos : 0<cur.size) (ptr : s.reg 145=.ptr (loc (cur.head pos).l)) :
    ∃t,(inspect dir).exec s=some t ∧ Frame s t ∧ t.reg 145=.ptr (loc (cur.head pos).l) ∧
      t.reg 146=.ptr (loc (cur.head pos).r) ∧
      responds t (row.probe dir) (cur.head pos) (hit (row.probe dir) (.edge (cur.head pos))) := by
  rw [cur.head_eq pos] at ptr ⊢
  let e := edgeAt L (cur.position 0) (cur.position_lt pos)
  have valid : e.Valid := (Overlay.edges_ordered ordered).1 _ (by
    unfold e;rw [←edges_get];exact List.getElem_mem _)
  have left : Sample s.heap (loc e.l) e.l := th.rows _ (List.getElem_mem _)
  have high : Sample s.heap (loc e.r) e.r := th.rows _ (List.getElem_mem _)
  obtain ⟨u,run,h,next,k⟩ := next_column th (cur.position_lt pos) ptr input.nil_
  have args : Input u node := ⟨(k _ (by decide)).trans input.nil_,(k _ (by decide)).trans input.zero,
    (k _ (by decide)).trans input.source⟩
  obtain ⟨t,o,test,frame,reply,ev⟩ := intersect_exec dir args (h ▸ stored) ((k _ (by decide)).trans ptr)
    next (h ▸ left) (h ▸ high) valid
  refine ⟨t,by simp only [inspect,Script.exec,run,test,Option.bind_some],⟨frame.heap.trans h,?_⟩,
    (frame.safe _ (by decide) (by decide)).trans ((k _ (by decide)).trans ptr),
    (frame.safe _ (by decide) (by decide)).trans next,evidence_responds ev reply⟩
  intro j m
  rcases m with l|rfl|rfl|rfl|rfl
  · exact (frame.safe _ (by omega) (by intro eq;subst j;contradiction)).trans
      (k _ (by intro eq;subst j;contradiction))
  all_goals exact (frame.safe _ (by decide) (by decide)).trans (k _ (by decide))

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
