module

public import DCH.Merger.CreateForwardInstall
public import DCH.Merger.Machine.CreateCutSamples
import Mathlib.Tactic

/-! Read the two labels already attached to the current clipped rows. The projection by point is a specification of a field on a reached node. -/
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

variable {labels : List EdgeNames} {ps : List Point} {K : Finset Shortcut}

/-- The label field of each visited clipped vertex, in list order. -/
structure Tags (xs : List Cell) (ps : List Point) (labels : List EdgeNames)
    (get : Point → EdgeNames) : Prop where
  fields : ps.map get=labels
  matchesAt : ∀p∈ps,NamesAt xs p (get p)

theorem tags (ord : sortedView ps) (stored : List.Forall₂ (NamesAt xs) ps labels) :
    ∃get, Tags xs ps labels get := by
  induction stored with
  | nil => exact ⟨fun _ => none,rfl,by simp⟩
  | @cons p tag ps ts correct _ ih =>
    obtain ⟨earlier,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨read_,same,valid⟩ := ih tail
    have away (q) (m : q∈ps) : Function.update read_ p tag q=read_ q :=
      Function.update_of_ne (fun eq => (earlier q m).ne (congrArg Prod.fst eq.symm)) _ _
    refine ⟨Function.update read_ p tag,?_,?_⟩
    · rw [List.map_cons,Function.update_self,List.map_congr_left away,same]
    · intro q m
      rcases List.mem_cons.mp m with rfl|before
      · rw [Function.update_self];exact correct
      · rw [away q before];exact valid _ before

theorem Tags.jump_table (tag : Tags xs (UpperChain (discretize T H)) labels get)
    (path : Thread heap root xs) (points : xs.map Cell.point=UpperChain T)
    (eq : clippedRegion (upperClosure T) K=clippedRegion (upperClosure T) H)
    (index : CreateShortcuts.Extents T K old)
    (active : ∀k∈K,k.effective T)
    (sep : (K : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    JumpTable T old (samples heap root get) := by
  have ord : sortedCells xs := (List.pairwise_map (f:=Cell.point) (R:=fun a b : Point => a.1<b.1)).mp
    (show Sorted (xs.map Cell.point) from points.symm ▸ upperChain_increasing T)
  intro g m
  have live := (index.members _).mpr ⟨g,m,rfl⟩
  have dom := index.geometry g m
  have loc := (g.cut.extent_survives live sep).trans dom
  have read_ (x) (tip : x=g.lo ∨ x=g.hi) :
      NamesAt xs (facePoint g.cut x) (get (facePoint g.cut x)) := by
    have vertex : facePoint g.cut x∈ClippedChain T K :=
      extent_end (fun _ mp => (mem_clippedRegion.mp mp).2 _ live) loc g.width tip
    apply tag.matchesAt
    simpa only [mem_upperChain,upperVertices,discretize_exact,ClippedChain,eq] using vertex
  obtain ⟨pre,mid,post,cut⟩ := cut_band points (active _ live) dom
  exact cut.sample path ord (read_ _ (.inl rfl)) (read_ _ (.inr rfl))

end ClipAccess

end DCH.Merger.Physical.PaperReplace
