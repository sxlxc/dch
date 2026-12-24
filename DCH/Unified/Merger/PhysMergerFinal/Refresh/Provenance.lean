module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Fate
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Reverse
import Mathlib.Tactic

/-! The two streams have no common row. A former reversed cell keeps
its open interior reversed even when an end becomes a temporary cut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)
open Launch (oldInner oldOuter edited family End Scanned)
open CutList
open CertRefine.Seed (Contains)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {i : Fin 24} {n k : ℕ}
  {pre post : List SiteData}


open Launch (StampedAt Trail)
open ContactBand (Left Right Change)
open Refine (Job Straddles)
open OracleArray Set

variable {a : Enclosed w t} {g g' : Heap} {x : SiteData}
  {l r : End w τ} {c d : Current w τ}
  {e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}

open Historical
abbrev Former (w : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  SiteBand (oldInner w τ) (oldOuter w τ) (family w τ)

def Provenance (a : Enclosed w t) (g : Heap) (τ : Params) (original : List SiteData) (bands : List (Former w τ))
    (curr : List SiteData) :=
  ∃ plans : List (Packet w τ), plans.flatMap Parcel.rows = curr ∧
    original.Forall₂ (Origin w τ) plans ∧
    bands.Forall₂ (fun band plan => plan.Live a g τ ∧ plan.Fits band.lo band.hi) plans

def Archived (w : Work root I J K G u b flip p xs h f src out) (τ : Params) (band : Former w τ) :=
  band.Sound (discretize (oldOuter w τ) (family w τ)) ∧ band.lo < band.hi ∧
  RoofSite (oldInner w τ) (edited w τ) (discretize (edited w τ) (family w τ))
    (family w τ) band.lo band.hi ∧
  clippedRegion (upperClosure (edited w τ)) (family w τ) ⊆
    clippedRegion (upperClosure (oldOuter w τ)) (family w τ)

theorem archived (ctx : Stage2Input τ (frontSource w.post)) :
    ∀ band ∈ ctx.w.faces.part.live.bands, Archived w τ band := by
  intro band mem
  obtain ⟨sound,lo,width,hi⟩ := ctx.w.faces.part.live.tiling.restrictions band mem
  exact ⟨sound,width,(RoofSite.on_domains ctx.fr.gp ctx.fr.dis
    (G:=family w τ) (fun k mk => (ctx.fr.cuts k mk).shrink Set.Subset.rfl ctx.fr.shrink)
    ctx.fr.domain).restrict lo hi,clippedRegion_mono ctx.fr.shrink _⟩

theorem reverse_piece {i j : EdgeEquality (oldInner w τ) (oldOuter w τ) (family w τ)}
    (mem : z ∈ stream true w.hist) (own : z.owner = none) (edit : Next a g τ z x)
    {view : SpliceView} {L : Finset Shortcut}
    (row : HistoricalRow τ view L (.reversed (.equality i) (.equality j)) (true,z))
    (valid : view.Valid (oldOuter w τ) (edited w τ))
    (gp : GeneralPosition (oldInner w τ ∪ oldOuter w τ : Finset Point))
    (dis : Disjoint (oldInner w τ) (oldOuter w τ))
    (triples : NoThreeCollinear (oldOuter w τ ∪ edited w τ : Finset Point))
    (shrink : upperClosure (edited w τ) ⊆ upperClosure (oldOuter w τ))
    (old : Archived w τ (.reversed (.equality i) (.equality j))) :
    Packed a g τ z i.point.1 j.point.1 [x] := by
  obtain ⟨rfl,alive⟩ := edit.reverse mem
  obtain ⟨sound,width,model,sub⟩ := old
  change i.point.1 < j.point.1 at width
  let D := UpperChain (discretize (edited w τ) (family w τ))
  obtain ⟨c,_⟩ := Updated.fresh (SiteEnd.equality i) (storedColumns D rfl) model
    ⟨le_rfl,width.le⟩ (storedColumns_valid _ rfl _) sub
  obtain ⟨d,_⟩ := Updated.fresh (SiteEnd.equality j) (storedColumns D rfl) model
    ⟨width.le,le_rfl⟩ (storedColumns_valid _ rfl _) sub
  have tile := reverse_stays i j width sound.2.2 c d model sub
  obtain ⟨checked,_,span,_⟩ := tile.restrictions _ List.mem_cons_self
  obtain ⟨_,_,west,east,both,_,_,empty⟩ := row
  obtain ⟨lc,rc⟩ := Refinement.reverse_gone gp dis triples shrink valid both west east c d
  refine ⟨.reverse (some x) c.reverseEnd d.reverseEnd,rfl,?_,⟨mem,own,alive⟩,c.reverse_column,
    d.reverse_column,span,checked⟩
  rw [lc,rc]
  exact ⟨rfl,mem,empty⟩

theorem separate (w : Work root I J K G u b flip p xs h f src out) :
    List.Disjoint (stream false w.hist) (stream true w.hist) := by
  have one : (w.hist.map Prod.snd).Nodup := List.Nodup.of_map SiteData.addr w.distinct
  intro z left right
  exact (List.nodup_append.mp ((collect w.hist).nodup_iff.mp one)).2.2 _ left _ right rfl

theorem split_next {o : Option SiteData} {rest curr : List SiteData}
    (edits : (o.toList ++ rest).Forall₂ (Next a g τ) curr) :
    ∃ left right, curr = left ++ right ∧ o.toList.Forall₂ (Next a g τ) left ∧
      rest.Forall₂ (Next a g τ) right := by
  cases o
  · exact ⟨[],curr,rfl,.nil,edits⟩
  cases edits with
  | cons edit more => exact ⟨[_],_,rfl,.cons edit .nil,more⟩

theorem Provenance.cons {old curr left : List SiteData} {band : Former w τ}
    {bands : List (Former w τ)} (head : Packed a g τ z band.lo band.hi left)
    (tail : Provenance a g τ old bands curr) : Provenance a g τ (z::old) (band::bands) (left ++ curr) := by
  obtain ⟨plan,rfl,origin,safe,fit⟩ := head
  obtain ⟨plans,rfl,origins,ok⟩ := tail
  exact ⟨plan::plans,rfl,.cons origin origins,.cons ⟨safe,fit⟩ ok⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
