module

public import DCH.Merger.Machine.ReplaceBlankMarked

/-! Clear just the outgoing slots on the predecessor and the new input vertices. All old clipped row labels remain valid, since no row lies in this closed interval. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs ClipAccess Stations
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {ports front : SourceFace.Slots}
local notation "BlankAt" => SourceFace.Blank (SplicePost.view (Opened.post x)) V T (Slab.G u) (Slab.ranges u) lo hi

def Opened.clearBlank (x : Opened s u p L) (slots : SourceFace.Slots) :=
  clearShells slots (x.leftCell::x.xs)

theorem Opened.Checked.blank_shells (ok : x.Checked lo hi) (resident : u.Resident s) :
    ShellEdit x.post.view V T (cells d s.A s.B) (x.post.chain d) x.leftCell x.rightCell x.xs ∧
    x.leftCell.point=lo ∧ x.rightCell.point=hi := by
  obtain ⟨ent⟩ := ok.entry
  have low : x.post.guards.before.getLast?.map Cell.point=some lo :=
    (x.post.neighbors false).trans ok.bracket.left
  have high : x.post.guards.after_.head?.map Cell.point=some hi :=
    (x.post.neighbors true).trans ok.bracket.right
  obtain ⟨left,leftEq,lc⟩ := Option.map_eq_some_iff.mp low
  obtain ⟨right,rightEq,rc⟩ := Option.map_eq_some_iff.mp high
  obtain ⟨pre,cut⟩ := List.getLast?_eq_some_iff.mp leftEq
  obtain ⟨rest,back⟩ := List.head?_eq_some_iff.mp rightEq
  have one : x.leftCell=left := by rw [leftCell,leftEq];rfl
  have two : x.rightCell=right := by rw [rightCell,rightEq];rfl
  rw [one,two]
  refine ⟨⟨SourceImage.points resident.bridge d,ent.scene.points d,⟨pre,rest,[x.post.guards.old],?_,?_⟩,
    x.post.valid,by rw [lc];exact ok.bracket.left,by rw [rc];exact ok.bracket.right⟩,lc,rc⟩
  · simp [x.post.guards.source,cut,back,List.append_assoc]
  · simp [SplicePost.chain,patched,cut,back,List.append_assoc]

theorem Opened.Checked.blank_ports (ok : x.Checked lo hi) (resident : u.Resident s) (edit : BlankAt)
    (fields : PortIndex (cells d s.A s.B) V u.G front) {tags : Point → EdgeNames}
    (labels : ∀p∈UpperChain (discretize V u.G),NamesAt (cells d s.A s.B) p (tags p)) :
    PortIndex (x.post.chain d) T u.G (x.clearBlank front).ret ∧
      (∀p∈UpperChain (discretize T u.G),NamesAt (x.post.chain d) p (tags p)) ∧
      (x.clearBlank front).time=8*L.length+9 := by
  obtain ⟨ent⟩ := ok.entry
  obtain ⟨sh,l,r⟩ := ok.blank_shells resident
  have off (q) (m : q∈ClippedChain T u.G) :
      q.1∉Set.Ico x.leftCell.point.1 x.rightCell.point.1 := by
    rw [l,r]
    exact fun hit => edit.blank ⟨q,edit.chain ▸ m,hit.1,hit.2.le⟩
  refine ⟨?_,?_,?_⟩
  · intro a b arc lt q
    exact (sh.cleared (ent.scene.sources d) fields arc lt q).trans
      ⟨And.left,fun h => ⟨h,off q h.1⟩⟩
  · intro q m a b arc pos
    have clip : q∈ClippedChain T u.G := by
      simpa only [mem_upperChain,upperVertices,discretize_exact,ClippedChain] using m
    have miss := mt (sh.bounds arc (pos.1.trans_lt pos.2)
      (q.1,edgeHeight a.point b.point q.1) ⟨pos,rfl⟩).mpr (off q clip)
    exact labels q (edit.discretized ▸ m) a b (sh.previous arc miss) pos
  · have len : x.xs.length=L.length := by
      simpa only [List.length_map] using congrArg List.length x.post.packetPoints
    rw [clearBlank,clear_time,List.length_cons,len]
    omega

end DCH.Merger.Physical.PaperReplace
