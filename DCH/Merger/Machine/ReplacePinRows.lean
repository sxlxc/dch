module

public import DCH.Merger.Machine.StationPinInstall
public import DCH.Merger.Machine.ReplaceShellCall

/-! Feed the exact predecessor, phase buffer and newly drawn tape to the pointer writer. The new family is the one installed by this same forward pass. -/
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

variable {X : Finset Point} {table : CandidateTable X} {other : CandidateTable (I.side d).toFinset}
  {K : Finset Shortcut} {start : ℕ} {selected : Point → ℕ}
  {sta : EdgeTape (UpperChain X) EdgeLabels} {archive : IndexedArchive table other K}

open Stations
variable {book : StationStore} {idx : Seeds}
local notation "oldNames" => Stations.directory d u.selected u.owners u.faces
local notation "nextNames" => Stations.directory d u.selected a.owners a.faces

variable {front : SourceFace.Slots} {call : TimeM ℕ StationStore}

open Set
variable {old now : GuideFields} {stamp : TimeM ℕ GuideFields} {cached : Stations.Guide}
local notation "lc" => Prod.fst (SiteEnd.point (RepairSlice.i (ExecutionBundle.slice r)))
local notation "rc" => Prod.fst (SiteEnd.point (RepairSlice.j (ExecutionBundle.slice r)))

def RepairTrace.pinBox (r : RepairTrace x) :=
  r.clip.clip.cursor.collect r.slice.i.point.1 r.slice.j.point.1

def RepairTrace.pinRows (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames) :=
  collectRows r.pinBox (r.frontDraw edge tags).ret.rows r.slice.i.point.1
    r.slice.i.toRight.1 r.slice.j.toLeft.1 r.slice.j.point.1

theorem RepairTrace.Checked.pin_rows (ok : r.Checked lo hi csp)
    (written : r.TapeWrites edge tags store fixed sweep a newTags newFixed) :
    Stations.Band (r.pinRows edge tags).ret lc rc T a.G ∧
    (∀z : Point,z.1∉Icc lc rc → z∈ClippedChain T a.G → z∈ClippedChain T u.G) ∧
    r.pinBox.middle.length≤6*L.length+52 := by
  obtain ⟨h⟩ := ok.fringe
  have low : lc≤r.slice.i.toRight.1 := owner_before false r.slice.i
  have high : r.slice.j.toLeft.1≤rc := neg_le_neg_iff.mp (owner_before true r.slice.j)
  have inside := h.guard_span
  have pasted := written.front
  unfold RepairTrace.FrontTape at pasted
  have agree (z : Point) (off : z.1∉Ioo r.slice.i.toRight.1 r.slice.j.toLeft.1) :
      z∈ClippedChain T u.G ↔ z∈ClippedChain T a.G := by
    have skip : OffJobs [r.frontJob] z.1 := by
      intro j mem
      obtain rfl := List.mem_singleton.mp mem
      exact off
    have yes := pasted.boundary _ skip z rfl
    rw [ClippedChain,r.region] at yes
    exact yes
  obtain ⟨strip,m,emitted⟩ := pasted.positions.member (job:=r.frontJob) List.mem_cons_self
  have eq := List.mem_singleton.mp m
  subst strip
  obtain ⟨order,members⟩ := band_exact r.clip.clip.cursor low high inside agree emitted.exactRows
  refine ⟨⟨order,members⟩,fun z off => (agree z ?_).mpr,?_⟩
  · exact fun pos => off ⟨low.trans pos.1.le,pos.2.le.trans high⟩
  have center : x.post.view.old.1∈Icc lc rc := ⟨low.trans inside.1.le,inside.2.le.trans high⟩
  have bound := (Sites.choice_size r.slice.part h.edit h.left h.right h.first h.last
    (Finset.union_comm (I.side (!d)).toFinset (I.side d).toFinset ▸ h.oldGP) h.oldDis.symm h.cuts h.shrink h.owners h.owned h.separate h.apart h.spaced).2
  rw [x.post.fresh] at bound
  exact (cursor_read r.clip.clip.cursor center).2.2.1.trans (by omega)

end DCH.Merger.Physical.PaperReplace
