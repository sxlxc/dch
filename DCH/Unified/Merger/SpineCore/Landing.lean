module
public import DCH.Merger.SearchSpineLanding
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineCore.PinSupport
public import DCH.Unified.Merger.SpineCore.Contacts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Axis
open Overlay Historical Seeding Exchange Set
open DisjointCoreWindow.History (Ranges Corresponds)
variable {S T : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable S}
  {other : CandidateTable T} {t : Params} {c : Columns} {d : Bool}
  {e f : EdgeEquality S T G} {i j : EdgeEquality T S K}
  {l h : ℝ} {xs ys zs : List SiteData}

open ReversePatch.Spine (land_first lift_landing)

theorem landing {p q : SiteEnd S T G} (s : Sites tab p q)
    (rows : List.Forall₂ (Corresponds t) (inside s) xs)
    (ref : Reflects t S T G xs c) (pos : l ∈ Ico p.point.1 q.point.1)
    (zone : l ∈ forwardZone S T G) (ne : ∀ a : EdgeEquality S T G, l ≠ a.point.1) :
    ∃ a, s.Landing l a ∧ ∃ z ∈ xs, c.lo z = a.point.1 ∧ l < c.hi z := by
  induction s generalizing xs with
  | done => exact (pos.2.not_ge pos.1).elim
  | @step p q r cell tail ih =>
    by_cases e : l < q.point.1
    · cases cell with
      | reverse u v _ neg => exact ((neg l ⟨pos.1.lt_of_ne (ne u).symm,e⟩).not_ge zone).elim
      | forward p q arc =>
        rw [inside] at rows
        cases rows with
        | cons hd _ =>
          obtain ⟨a,b⟩ := ref _ List.mem_cons_self _ _ hd.low hd.high
          exact ⟨_,land_first ⟨pos.1,e⟩,_,List.mem_cons_self,a,e.trans_eq b.symm⟩
    have m : l ∈ Ico q.point.1 r.point.1 := ⟨le_of_not_gt e,pos.2⟩
    cases cell with
    | reverse =>
      obtain ⟨_,ld,ms⟩ := ih rows ref m
      exact ⟨_,lift_landing ld,ms⟩
    | forward =>
      rw [inside] at rows
      cases rows with
      | cons _ rest =>
        obtain ⟨_,ld,z,mz,k⟩ := ih rest (fun _ n => ref _ (.tail _ n)) m
        exact ⟨_,lift_landing ld,z,.tail _ mz,k⟩

variable {x : Data} {A I : Inputs} {hheap : Heap}

def Pins (x : Data) (t : Params) (c : Columns) (h : Heap) :=
  ∀ v ∈ x.all, Enabled x v → ∀ z ∈ spine x, (v.eval t).1 ∈ Ico (c.lo z) (c.hi z) →
    v.side ≠ z.polarity → Extract.Pin h v (.ptr z.addr)

theorem pinned {base : Heap} {r : ℕ} (graph : Graph x r base) (cert : BareCertificate t A x) (pad : TieBookWrapper.Padded I A)
    (s : Shape t A x c) (pins : Pins x t c hheap) (d : Bool) : Pinned t A x hheap c d := by
  intro P v mv active pos zone
  have dir := cert.directions d
  have m : v.eval t ∈ upperVertices (A.side d).toFinset := by
    rw [←mem_upperChain,←pad.legal.side_canonical,←dir.source]
    exact List.mem_map_of_mem mv
  have ne (a : EdgeEquality (A.side (!d)).toFinset (A.side d).toFinset (x.family t d)) :
      (v.eval t).1 ≠ a.point.1 := by
    obtain ⟨b,e⟩ := P.strip.toGeometry.cross P.strip.lo P.strip.hi a (P.range a)
    rw [←e]
    exact b.no_vertex m
  obtain ⟨a,ld,z,mz,eq,lt⟩ := landing P.archive P.ordinary (s.bounds d)
    ⟨pos.1,pos.2.lt_of_ne (ne P.f)⟩ zone ne
  rw [←s.streams] at mz
  have hit := (List.mem_filter.mp mz).1
  refine ⟨_,ld,_,hit,eq,lt,pins _ (inAll mv) (enabled_of_pin graph dir mv active) _ hit ⟨eq.le.trans ld.le,lt⟩ ?_⟩
  have side := beq_iff_eq.mp (List.mem_filter.mp mz).2
  rw [DisjointCoreFront.lane_side graph mv,side]
  cases d <;> decide

end Axis

end DCH.Unified.Merger.SpineCore.Init
