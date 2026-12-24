module

public import DCH.Merger.SearchSpineMarks
public import DCH.Merger.SearchSpineFinger
import Mathlib.Tactic

/-! A guard test dereferences one record and at most one predecessor
link. The terminal guard shares the header and uses the incoming cell. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

/-- Charge the header test, a predecessor read, the payload pointer and
the three guard fields. The nonterminal branch needs only five reads. -/
def probe (g : Store) (l : Ref) : TimeM ℕ (Option Signal) := do
  TimeM.tick 6
  return if l=none then (g.payload (g.prev l)).map (fun x => x.2.2.2.2)
         else (g.payload l).map (fun x => x.2.2.2.1)

theorem probe_time (g : Store) (l : Ref) : (probe g l).time=6 := rfl

theorem Line.ref_eq (line : Line a b xs) (m : x∈xs) :
    atGuard b x.1=ref x := by
  have ⟨_,low,high⟩ := line.bounds m
  have ne : x.1≠b := fun eq => (low.trans_le high).ne (congrArg Prod.fst eq)
  simp [atGuard,ne,ref]

theorem Resident.probe (live : Resident g ss rev) (width : u≠w) (mem : i∈u::ss.records) :
    (Spine.probe g (atGuard w.point i.point)).ret=some (signal i) := by
  obtain ⟨xs,cv,valid⟩ := live
  have sub : ss.slots++held rev⊆xs := fun _ m => cv.2.mem_iff.mpr m
  obtain ⟨out,back⟩ := incident (ss:=ss) (marks ss rev) mem
  rcases out with eq|yes
  · subst i
    obtain ⟨x,m,end_,light⟩ := (back.resolve_left width).mono sub
    have prev := (next_guard valid.chain cv.1 m).2
    rw [cv.1.ref_eq m,end_] at prev
    have read := (valid.live (ref x) x).mpr ⟨m,rfl⟩
    have header : atGuard w.point w.point=none := by simp [atGuard]
    rw [header] at prev
    simp only [Spine.probe,TimeM.ret_bind,TimeM.ret_pure,header,↓reduceIte,prev,read,
      Option.map_some,light]
  · obtain ⟨x,m,start_,light⟩ := yes.mono sub
    have name := cv.1.ref_eq m
    rw [start_] at name
    have read := (valid.live (ref x) x).mpr ⟨m,rfl⟩
    have ne : ref x≠none := by simp [ref]
    simp only [Spine.probe,TimeM.ret_bind,TimeM.ret_pure,name,ne,↓reduceIte,read,
      Option.map_some,light]

end Spine
end DCH.Merger.ReversePatch
