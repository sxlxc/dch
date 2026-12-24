module

public import DCH.Merger.Machine.ScanLabelStitch
public import DCH.Merger.Machine.ScanSourcePair
public import DCH.Merger.Machine.ReplaceCrossCall

/-! Renew the edited source labels at the two saved splice guards.
The new tape and the stationary tape use the shell addresses of the
same spliced source lists as bridge publication. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open ApplyShortcuts SpliceView Cslib.Algorithms.Lean
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {labels : List EdgeNames}
  {sta : EdgeTape (UpperChain (I.side (!d)).toFinset) EdgeLabels}
local notation "oldLabels_" => List.Forall₂ (NamesAt (cells d A B)) (UpperChain (discretize V G)) labels
local notation "newClip_" => UpperChain (discretize T G)
local notation "current_" => post.chain d

/-- The local access path, new labels and exact charge for their
construction. The field after the high guard is read once. -/
structure TapeRenewal (post : SplicePost was t I d p L root l r A B es xs slots)
    (v : Mem) (G : Finset Shortcut) (labels : List EdgeNames) where
  left : Cell
  right : Cell
  tail_ : List Cell
  ports : v.reg 7=.ptr left.addr ∧ v.reg 8=.ptr right.addr
  walk : Links v.heap 1 ((left::xs++[right]).map Cell.addr) (head tail_)
  column : post.view.leftEnd=some left.point ∧ post.view.rightEnd=some right.point
  out : LabelSplice (post.chain d) labels (UpperChain (discretize T G))
    (labelCenter left right xs tail_.head? (centerPart (UpperChain (discretize T G)) left.point.1 right.point.1)).ret
  space : (labelCenter left right xs tail_.head? (centerPart (UpperChain (discretize T G)) left.point.1 right.point.1)).ret.length≤
    6*(L.length+2)
  time : (labelCenter left right xs tail_.head? (centerPart (UpperChain (discretize T G)) left.point.1 right.point.1)).time≤
    80*L.length+176

theorem BridgeEntry.renew_labels (ent : BridgeEntry post prior v room)
    (legal : LegalReplace I d p L) {lo hi : Point} (lp : post.view.leftEnd=some lo) (hp : post.view.rightEnd=some hi)
    {ms : List MarkedVertex} (rep : ApplyShortcuts.Rep S V G ms) (known : oldLabels_) :
    Nonempty (TapeRenewal post v G labels) := by
  have low : post.guards.before.getLast?.map Cell.point=some lo := (post.neighbors false).trans lp
  have high : post.guards.after_.head?.map Cell.point=some hi := (post.neighbors true).trans hp
  obtain ⟨left,leftEq,rfl⟩ := Option.map_eq_some_iff.mp low
  obtain ⟨right,rightEq,rfl⟩ := Option.map_eq_some_iff.mp high
  obtain ⟨pre,cut⟩ := List.getLast?_eq_some_iff.mp leftEq
  obtain ⟨rest,back⟩ := List.head?_eq_some_iff.mp rightEq
  have shape : current_=pre++(left::xs++right::rest) := by
    simp [SplicePost.chain,patched,cut,back,List.append_assoc]
  have sorted : sortedCells (current_) := by
    have key :=
      (show ((current_).map Cell.point).Pairwise (fun a b => a.1<b.1) from
      by rw [ent.scene.points];exact upperChain_increasing _)
    rw [List.pairwise_map] at key
    exact key
  have len : xs.length=L.length := by simpa using congrArg List.length post.packetPoints
  rw [post.guards.source,cut,back,List.append_assoc,List.singleton_append] at known
  rw [shape] at sorted
  obtain ⟨⟨joined⟩,peak,cost⟩ := label_stitch post.valid legal.shrinking lp hp rep sorted
    (len.trans (congrArg List.length post.fresh.symm)) known
  have path := (ent.scene.sources d).forward.2
  rw [shape,show (left::xs++right::rest)=(left::xs++[right])++rest by simp,List.map_append,
    List.map_append,links_append,links_append] at path
  refine ⟨left,right,rest,⟨?_,?_⟩,?_,⟨lp,hp⟩,?_,by rw [←len];exact peak,by rw [←len];exact cost⟩
  · rw [ent.ports 7 (by decide),post.ports.2.2.1,leftEq];rfl
  · rw [ent.ports 8 (by decide),post.ports.2.2.2.1,rightEq];rfl
  · cases rest <;> exact path.2.1
  · rw [shape]
    exact joined

theorem TapeRenewal.both (renew : TapeRenewal post v G labels) (ent : BridgeEntry post prior v room)
    (fixed : OriginTape (cells (!d) A B) sta) :
    SourceTapes post.chain d sta renew.out.tape := by
  have stored := ent.scene.points (!d)
  rw [fixedSide] at stored
  refine ⟨stored,ent.scene.points d,?_,renew.out.origin⟩
  simpa [SplicePost.chain,patched] using fixed

end DCH.Merger.Physical.PaperReplace
