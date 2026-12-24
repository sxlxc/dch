module

public import DCH.Merger.SourceFaceWrites
public import DCH.Merger.Machine.SourceFaceIndex
public import DCH.Merger.Machine.StationLine
import Mathlib.Tactic

/-! A saved station seed is a pointer to an edge on the stationary input. Its first shell gives the same two-slot lookup as a newly found intersection. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Cslib.Algorithms.Lean
open Set ApplyShortcuts ShortcutRuns
open scoped Classical


namespace ClipAccess
variable {heap : Storage} {root : ℕ} {xs pre post mid : List Cell} {u w : Cell}
  {p : Point} {get : Point → EdgeNames} {T : Finset Point} {H : Finset Shortcut}
  {old : List CutGuard} {g : CutGuard}

open CreateShortcuts
variable {labels : List EdgeNames} {ps ys : List Point} {K : Finset Shortcut}

open SourceFace
variable {slots : SourceFace.Slots} {i : ℕ} {aux : ReverseFingers}

open Historical OracleArray
variable {S : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
  {sta : EdgeTape (UpperChain S) EdgeLabels} {book : StationStore}
  {a b : SiteEnd S T G} {site : Sites tab a b} {names : SiteEnd S T G → ℕ}
  {port : SiteEnd S T G → EndPort} {faces : Point → EndRow}
  {e : EdgeEquality S T G} {z : StationNode}

theorem lift_edge {f : Edge} (m : f∈Sweep.model xs) :
    ∃u w,Sweep.SourceEdge xs u w ∧ f=⟨u.point,w.point⟩ := by
  induction xs with
  | nil => cases m
  | cons c rest ih =>
    rw [Sweep.model_cons] at m
    rcases List.mem_cons.mp m with rfl|mem
    · exact ⟨c,_,⟨[],rest,rfl,rfl⟩,rfl⟩
    obtain ⟨u,w,arc,rfl⟩ := ih mem
    exact ⟨u,w,arc.cons _,rfl⟩

theorem edge_seed (points : xs.map Cell.point=UpperChain S) (src : OriginTape xs sta)
    (seed : z.seed.Valid (.equality e)) :
    ∃u w,Sweep.SourceEdge xs u w ∧ e.point.1∈Ioo u.point.1 w.point.1 ∧
      e.point.2=edgeHeight u.point w.point e.point.1 ∧
      ∃data,sta.data[z.seed.index]?=some data ∧ data.left=namesOf u w := by
  obtain ⟨_,bound,hit⟩ := seed.2
  let f := edgeAt (UpperChain S) z.seed.index bound
  have m : f∈Sweep.model xs := by
    rw [Sweep.model,points,show f=_ from (edges_get _ _ bound).symm]
    exact List.getElem_mem _
  obtain ⟨u,w,arc,eq⟩ := lift_edge m
  change f.On e.point at hit
  rw [eq] at hit
  have vertex (b : Cell) (m : b∈xs) : b.point∈upperVertices S := by
    rw [←mem_upperChain,←points]
    exact List.mem_map_of_mem m
  have le : u.point.1<e.point.1 := hit.1.1.lt_of_ne (e.no_vertex (vertex _ arc.members.1))
  have ri : e.point.1<w.point.1 := hit.1.2.lt_of_ne (e.no_vertex (vertex _ arc.members.2)).symm
  obtain ⟨_,left,_⟩ := src.at_ z.seed.index bound
  change NamesAt xs f.l _ at left
  rw [eq] at left
  refine ⟨u,w,arc,⟨le,ri⟩,hit.2,sta.atEdge _ bound,?_,left u w arc ⟨le_rfl,le.trans ri⟩⟩
  rw [Array.getElem?_eq_getElem (by rwa [sta.size])]
  rfl


/-- The saved case follows the station, stationary edge, port and
clipped row pointers. The final neighbor check uses the same focus
as the fresh case. Station indices and row views name existing links. -/
def savedCross (book : StationStore) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (edge : ℕ → Option Incident) (i : ℕ) : Option CrossFinger := do
  let node ← book i
  let source ← sta.data[node.seed.index]?
  let (l,_) ← source.left
  let pair ← edge l
  let q := node.seed.origin
  let at_ := SourceFace.focus q.1 pair
  return ⟨q,at_.1,at_.2⟩

def fingerView (book : StationStore) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (slots : SourceFace.Slots) (thread : Point → Incident) : ReverseFingers :=
  let edge := fun i => (slots i).pointer.map thread
  ⟨savedCross book sta edge,edge⟩

theorem saved_ready (points : xs.map Cell.point=UpperChain S) (src : OriginTape xs sta)
    (seed : z.seed.Valid (.equality e)) (read_ : book i=some z)
    (ready : aux.saved=savedCross book sta aux.edge) (index : PortIndex xs S K slots)
    (linked : PortIndex.Linked aux S K slots) (rev : ∀k∈K,k.Local (upperClosure T) (upperClosure S)) :
    ∃v,aux.saved i=some v ∧ ∃cur : Reestablish.Cursor (UpperChain (discretize S K)) e.point.1,v.Provides e.point cur := by
  obtain ⟨u,w,arc,col,height,data,at_,left⟩ := edge_seed points src seed
  obtain ⟨cur,pair,slot,focused⟩ :=
    index.raw points linked arc (col.1.trans col.2) e.point col height (stationary_contact (g:=e) rev (Set.Subset.refl _))
  have orig : z.seed.origin=e.point := seed.1
  refine ⟨⟨e.point,cur.before,cur.after⟩,?_,cur,rfl,rfl,rfl⟩
  simp [ready,savedCross,read_,at_,left,namesOf,slot,orig,focused]

theorem held_of_mem (line : StationLine book names port site)
    {q : SiteEnd S T G} (mem : q∈a::site.records) :
    ∃z : StationNode,z.Held book names port q := by
  induction line with
  | point p z hold =>
    have eq : q=p := by simpa [Sites.records] using mem
    subst q;exact ⟨z,hold⟩
  | step _ u _ l _ _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨u,l⟩
    exact ih later

end ClipAccess

end DCH.Merger.Physical.PaperReplace
