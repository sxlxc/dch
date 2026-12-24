module
public import DCH.Unified.Merger.TwoPhaseEngine.BandTurns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open Fusion ArchiveWindow Exchange PhysMergerStep
namespace Second
variable {S T U : Finset Point} {H L : Finset Shortcut} {tab : CandidateTable T}
  {τ : Params} {bs : List (SiteBand S T H)} {sta edit : List SiteData}
local notation "B" => SiteBand S T H

def Group (τ : Params) (U : Finset Point) (z : HeldSegment S L tab) (rows : List SiteData) :=
  aligned τ z.cells rows ∧ SiteBand.Tiling U z.a.point.1 z.b.point.1 (cellBands z.cells) ∧
    ReverseRows rows false

def Woven (τ : Params) (U : Finset Point) (op : Opposite (K:=L) tab bs)
    (sta edit : List SiteData) (fresh : List (Bool × SiteData)) :=
  Weaves op sta edit fresh ∧ ∃ groups, groups.flatten = edit ∧ op.blocks.Forall₂ (Group τ U) groups

private theorem weave_groups {pieces : List (HeldSegment S L tab)} {groups : List (List SiteData)}
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    (shape : ∀ z ∈ bs, Whole z) (headers : (bs.filter isForward).Forall₂ (Plain τ) sta)
    (edges : Turns bs)
    (cols : pieces.map Seeding.columns = bs.filterMap reverseColumns)
    (aligned : pieces.Forall₂ (Group τ U) groups) :
    ∃ op : Opposite (K:=L) tab bs, ∃ fresh, Weaves op sta groups.flatten fresh ∧ op.blocks = pieces ∧
      ∀ d, Follows (Second.Direction.first bs d) fresh := by
  induction bs generalizing sta pieces groups with
  | nil =>
    cases headers
    cases pieces with
    | nil => cases aligned;exact ⟨.done,[],⟨rfl,rfl,rfl⟩,rfl,.done⟩
    | cons => contradiction
  | cons band bs ih =>
    have good := shape _ List.mem_cons_self
    have tail : ∀ z ∈ bs, Whole z := fun _ m => shape _ (.tail _ m)
    obtain ⟨next,later⟩ := edges
    cases band with
    | ordinary b =>
      cases b with
      | inverted => cases good
      | normal p q =>
        change List.Forall₂ _ (_ :: bs.filter isForward) sta at headers
        cases headers with
        | @cons _ z _ zs plain remaining =>
          obtain ⟨op,rows,⟨ord,l,r⟩,eq,thread⟩ := ih tail remaining later cols aligned
          refine ⟨.forward p q op,(false,z)::rows,⟨congrArg (false :: ·) ord,congrArg (z :: ·) l,r⟩,eq,?_⟩
          intro d
          refine .step plain.1 ?_
          change Follows (switch false z) rows
          rw [plain.turn,←next]
          exact thread _
    | reversed lo hi =>
      cases lo with
      | cut => cases good
      | equality e =>
      cases hi with
      | cut => cases good
      | equality f =>
      cases aligned with
      | nil => contradiction
      | @cons z block more rows hit rest =>
        obtain ⟨same,cs⟩ := List.cons.inj cols
        obtain ⟨op,fresh,⟨ord,l,r⟩,eq,thread⟩ := ih (sta:=sta) tail headers later cs rest
        have left := opposite_point cuts e z.a (Prod.mk.inj same).1
        have right := opposite_point cuts f z.b (Prod.mk.inj same).2
        refine ⟨.reverse e f z.a z.b left right z.cells op,block.map (Prod.mk true) ++ fresh,
          ⟨?_,?_,?_⟩,congrArg (z :: ·) eq,?_⟩
        · simp [order,ord,aligned_size hit.1,Function.comp_def,List.map_const']
        · simpa [stream,List.filter_map,Function.comp_def] using l
        · simp [stream,List.filter_map,Function.comp_def] at r ⊢
          exact r
        intro d
        apply hit.2.2
        have start := thread false
        change Second.Direction.first bs false = false at next
        rw [next] at start
        exact start

theorem stack_weave {base h : Heap} {w : Word} {zs : List SiteData} {mode rel}
    {blocks : List (HeldSegment S L tab)}
    (stack : CoalescingStack mode base rel h w bs.reverse zs blocks.reverse)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (headers : ∀ a z, rel a z → Plain τ a z) (edges : Turns (interiorBands bs))
    (actual : Segments τ U blocks edit) :
    ∃ op : Opposite (K:=L) tab (interiorBands bs), ∃ fresh, Woven τ U op zs.reverse edit fresh ∧
      ∀ d, Follows (Second.Direction.first (interiorBands bs) d) fresh := by
  obtain ⟨left,right⟩ := stack.models
  rw [List.reverse_reverse] at left
  simp only [List.reverse_reverse] at right
  obtain ⟨pieces,groups,cols,rfl,aligned⟩ := actual
  obtain ⟨op,fresh,woven,blocks,flow⟩ := weave_groups cuts (interior_whole bs) (left.imp headers) edges
    (cols.trans right) (show pieces.Forall₂ (Group τ U) groups from aligned)
  exact ⟨op,fresh,⟨woven,groups,rfl,blocks.symm ▸ aligned⟩,flow⟩

end Second

end DCH.Unified.Merger.TwoPhaseEngine
