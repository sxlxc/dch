module

public import DCH.Merger.Machine.ReplacePortState
public import DCH.Merger.Machine.SourceEdgeWrite

/-! Refresh the open source run at the two registers saved by the splice. The center produced by Apply Shortcuts is already available. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open ReverseJobs
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {tags : Point → EdgeNames}

variable {store : CutStore} {fixed : Point → EdgeNames} {sweep : Sweep} {N : Finset Shortcut}

open ClipAccess
variable {img : SourceImage (I.replace d p L)} {newTags newFixed : Point → EdgeNames}

variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {initial : Point → EdgeNames}

variable {ports : SourceFace.Slots}

open ApplyShortcuts

def RepairTrace.shellPatch (r : RepairTrace x) (tags : Point → EdgeNames) (ports : SourceFace.Slots) :=
  patchPorts x.v.heap (headers s.l s.r d) tags r.clip.renew.left r.clip.renew.right
    x.xs ports r.clip.prepared.ret.2

theorem RepairTrace.ForwardStep.shellPatch
    (step : r.ForwardStep img edge tags handle lo hi reuse csp)
    (resident : u.Resident s) (legal : LegalReplace I d p L)
    (index : PortIndex (cells d s.A s.B) V u.G ports) :
    let out := r.shellPatch tags ports
    PortIndex (x.post.chain d) T r.retained out.ret ∧ out.time≤656*L.length+1310 := by
  obtain ⟨ent⟩ := step.checked.start.entry
  let renew := r.clip.renew
  have low : x.post.guards.before.getLast?.map Cell.point=some renew.left.point :=
    (x.post.neighbors false).trans renew.column.1
  have high : x.post.guards.after_.head?.map Cell.point=some renew.right.point :=
    (x.post.neighbors true).trans renew.column.2
  obtain ⟨left,leftEq,lc⟩ := Option.map_eq_some_iff.mp low
  obtain ⟨right,rightEq,rc⟩ := Option.map_eq_some_iff.mp high
  obtain ⟨pre,cut⟩ := List.getLast?_eq_some_iff.mp leftEq
  obtain ⟨rest,back⟩ := List.head?_eq_some_iff.mp rightEq
  have edit : ShellEdit x.post.view V T (cells d s.A s.B) (x.post.chain d) left right x.xs := by
    refine ⟨SourceImage.points resident.bridge d,ent.scene.points d,⟨pre,rest,[x.post.guards.old],?_,?_⟩,
      x.post.valid,by rw [lc];exact renew.column.1,by rw [rc];exact renew.column.2⟩
    · simp [x.post.guards.source,cut,back,List.append_assoc]
    · simp [SplicePost.chain,patched,cut,back,List.append_assoc]
  have addr : left.addr=renew.left.addr := by
    have eq := renew.ports.1
    rw [ent.ports 7 (by decide),x.post.ports.2.2.1,leftEq] at eq
    exact Word.ptr.inj eq
  let ps := r.clip.prepared.ret.2
  have rows : ps=centerPart (UpperChain (discretize T u.G)) renew.left.point.1 renew.right.point.1 :=
    r.clip.clip.center
  have patched := edit.write (ent.scene.sources d) index step.labels.matchesAt
    (ps:=ps) (by rw [lc,rc];exact rows)
  have same : r.shellPatch tags ports =
      patchPorts x.v.heap (headers s.l s.r d) tags left right x.xs ports ps := by
    change patchPorts _ _ _ renew.left renew.right _ _ ps=_
    simp only [patchPorts,clearShells,addr,rc]
  have short : ps.length≤6*(L.length+2) := by
    rw [rows,←congrArg List.length x.post.fresh]
    exact (center_sizes x.post.valid legal.shrinking (u:=renew.left) (v:=renew.right)
      renew.column.1 renew.column.2 resident.marks.geometry).2
  have len : x.xs.length=L.length := by simpa using congrArg List.length x.post.packetPoints
  rw [same]
  refine ⟨?_,(patch_time ..).trans (by omega)⟩
  intro c f arc lt q
  rw [ClippedChain,r.region]
  exact patched c f arc lt q

end DCH.Merger.Physical.PaperReplace
