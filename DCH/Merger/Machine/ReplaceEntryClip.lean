module

public import DCH.Merger.Machine.ReplaceClipEntry
public import DCH.Merger.ClipNavigationIndex

/-! Read the clipped predecessor from the occurrence named by the locator. Retain the addressed extent writes on the exact applied label pass. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex ApplyShortcuts SpliceView Cslib.Algorithms.Lean
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {ms : List MarkedVertex} {labels : List EdgeNames}
  {ranges : List CutGuard} {get : Shortcut→CutGuard} {mark : ℕ→Option MarkedVertex}
  {finger : Reestablish.Cursor (UpperChain (discretize (I.side d).toFinset G)) post.view.old.1}
local notation "clip_" => ClipEntry post v G ms labels finger
local notation "owners_" => ApplyShortcuts.AddressIndex S V G ms ranges get

def MarkTable (chain : List Cell) (ms : List MarkedVertex) (mark : ℕ→Option MarkedVertex) :=
  ∀c∈chain,∃z∈ms,mark c.addr=some z ∧ z.p=c.point

/-- Read the shell and its mark, follow the optional owner and compare
with the stored right extent. No walking from the end of a source chain. -/
def readClipped (h : Storage) (a : ℕ) (d : Bool) (mark : ℕ→Option MarkedVertex)
    (get : Shortcut→CutGuard) : TimeM ℕ (Option Point) := do
  TimeM.tick 18
  pure (do
    let .ptr i ← read h a (SharedHandle.side d) | none
    let z ← mark i
    some (predecessorOf z get))

def FoundClip (post : SplicePost was t I d p L root l r A B es xs slots)
    (mark : ℕ→Option MarkedVertex) (get : Shortcut→CutGuard)
    (finger : Reestablish.Cursor (UpperChain (discretize V G)) post.view.old.1) : Prop :=
  let answer := readClipped t.heap (post.loc p) d mark get
  answer.ret=finger.before.head? ∧ answer.time=18

theorem SplicePost.read_clipped (post : SplicePost was t I d p L root l r A B es xs slots)
    (idx : owners_) (found : MarkTable (cells d A B) ms mark) :
    ∃finger : Reestablish.Cursor (UpperChain (discretize V G)) post.view.old.1,FoundClip (G:=G) post mark get finger := by
  have mem : post.guards.old∈cells d A B :=
    (congrArg (fun cs => post.guards.old∈cs) post.guards.source).mpr (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨z,m,rd,key⟩ := found _ mem
  have pre := idx.predecessor z m
  have eq := key.trans (post.guards.point.trans post.old.symm)
  have cur : Predecessor (discretize V G) post.view.old.1 (predecessorOf z get) := by
    rw [←eq]
    exact pre
  obtain ⟨finger,head_⟩ := cur.cursor
  refine ⟨finger,?_,rfl⟩
  simp [readClipped,post.retiring.2.1,rd,head_]

def extentWork (get : Shortcut→CutGuard) (c : ApplyShortcuts.Cursor) (L : List Point) :=
  ShortcutExtentRepair.visits (c.view L) (apply c L).discard get (c.owners L).candidates

def ExtentsReady (ranges : List CutGuard) (get : Shortcut→CutGuard) (clip : clip_) : Prop :=
  let at_ := clip.clip.at_
  let written := ShortcutExtentRepair.writes (at_.owners L) get
  let changed := apply at_ L
  written.length≤3 ∧ extentWork get at_ L≤21*L.length+73 ∧
    AddressIndex S T (retain G changed.discard) changed.chain
      (ranges.filterMap (ShortcutExtentRepair.after written)) (ShortcutExtentRepair.advanceRead written get)

theorem ClipEntry.extents (clip : clip_) (idx : owners_) (legal : LegalReplace I d p L) :
    ExtentsReady ranges get clip := by
  have same : clip.clip.at_.view L=post.view :=
    (congrArg clip.clip.at_.view post.fresh.symm).trans clip.clip.same
  have valid : (clip.clip.at_.view L).Valid V T := by rw [same];exact post.valid
  obtain ⟨after_,count,time,_⟩ := idx.update clip.clip.at_ L clip.clip.source valid legal.shrinking
  exact ⟨count,(Nat.le_add_left _ _).trans time,after_⟩

end DCH.Merger.Physical.PaperReplace
