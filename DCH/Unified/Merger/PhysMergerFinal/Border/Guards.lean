module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Merge
public import DCH.Unified.Merger.TwoPhaseEngine.StampTransfer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}



open PacketSite SplitterFast Splitter Splitter.ClosedTree
open FingerTree24Mut (Item)
open FingerTree24SplitJoin (Rep)
variable {x : SiteData} {a f : Heap} {u y : ArchivePath.State}
  {c : ProtectedColoring x.entries.length}


open DisjointCoreCreate.Payload (Path entry key)
open FingerTree24Mut (Step)
open CertRefine
variable {vs : List Loc} {b : Heap} {left right : Bool} {w : SiteData} {r : ℝ}


variable {z : SiteData} {V : Finset Point}

theorem Joined.guards (joined : Joined x w vs z)
    (lo : z.lo.matches τ false p) (hi : z.hi.matches τ true q)
    (len : x.keys.length = x.inner.length)
    (items : z.inner = x.inner ++ vs ++ w.inner)
    (left : ∀ v : SiteInput S, v.p ∈ x.inner.map (Loc.eval τ) → ¬siteBlue q.blueExit v)
    (right : ∀ v : SiteInput S, v.p ∈ w.inner.map (Loc.eval τ) → ¬siteRed p.redExit v) :
    Stamp.Guards τ S T H z := by
  obtain ⟨c,tree,red,blue,_⟩ := joined
  refine fun _ => ⟨c,tree,?_⟩
  intro a d low high rows points
  have er : p.redExit = a.redExit := Stamp.same_exit lo low
  have eb : q.blueExit = d.blueExit := Stamp.same_exit hi high
  have size : x.entries.length = x.inner.length := by simp [SiteData.entries,len]
  rw [items,List.map_append,List.map_append] at points
  rw [←er,←eb]
  have atKey (i : ℕ) (h : i < rows.length) :
      ∃ hx : i < ((x.inner.map (Loc.eval τ) ++ vs.map (Loc.eval τ)) ++
          w.inner.map (Loc.eval τ)).length,
        rows[i].p = ((x.inner.map (Loc.eval τ) ++ vs.map (Loc.eval τ)) ++
          w.inner.map (Loc.eval τ))[i] := by
    have m : i < (rows.map SiteInput.p).length := by simpa using h
    have hh := m
    rw [points] at hh
    refine ⟨hh,?_⟩
    have ee := congrArg (fun xs => xs[i]?) points
    rw [List.getElem?_eq_getElem m, List.getElem?_eq_getElem hh, List.getElem_map] at ee
    exact Option.some.inj ee
  constructor
  · intro i h eq
    obtain ⟨_,e⟩ := atKey i h
    apply right
    have cut : (x.inner.map (Loc.eval τ) ++ vs.map (Loc.eval τ)).length ≤ i := by
      rw [List.length_append,List.length_map,List.length_map];omega
    rw [e,List.getElem_append_right cut]
    exact List.getElem_mem _
  intro i h eq
  obtain ⟨_,e⟩ := atKey i h
  apply left
  have cut : i < (x.inner.map (Loc.eval τ)).length := by rw [List.length_map];omega
  have cut' : i < (x.inner.map (Loc.eval τ) ++ vs.map (Loc.eval τ)).length := by
    rw [List.length_append];omega
  rw [e,List.getElem_append_left cut',List.getElem_append_left cut]
  exact List.getElem_mem _

end DCH.Unified.Merger.PhysMergerFinal.Border
