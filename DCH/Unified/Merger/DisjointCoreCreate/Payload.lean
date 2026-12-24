module
public import DCH.Unified.Merger.DisjointCoreCreate.CutFinish
public import DCH.Merger.JoinedRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Overlay Seeding
namespace Archive

variable {S T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
  {p q : SiteEnd S T G} {t : Params}

theorem payload (cell : HeldCell tab p q) :
    cellPoints cell = closedPart (UpperChain S) p.point.1 q.point.1 := by
  cases cell with
  | payload a => exact SliceRows.points a.valid.1
  | joined _ _ _ _ _ _ rows => exact rows.points

def intervals (lo : ℝ) : List ℝ → List ColumnBand
  | [] => []
  | hi::rest => (lo,hi)::intervals hi rest

def Matches (t : Params) (S T : Finset Point) (G : Finset Shortcut)
    (span : ColumnBand) (s : SiteData) :=
  (∀ a : SiteEnd S T G, a.point.1 = span.1 → s.lo.matches t false a) ∧
  (∀ b : SiteEnd S T G, b.point.1 = span.2 → s.hi.matches t true b) ∧
  s.inner.map (Loc.eval t) = closedPart (UpperChain S) span.1 span.2

theorem align {st : StoredSites p q} {hs : HeldSites tab p q} (a : Carries tab st hs)
    {ss : List SiteData} (rows : List.Forall₂ (Matches t S T G) (intervals p.point.1 st.cuts) ss) :
    aligned t hs ss := by
  induction a generalizing ss with
  | done =>
    cases rows
    rfl
  | @step p q b _ _ arc _ ih =>
    rw [StoredSites.cuts,intervals] at rows
    cases rows with
    | cons hd rest =>
      exact ⟨hd.1 p rfl,hd.2.1 q rfl,hd.2.2.trans (payload (.payload arc)).symm,ih rest⟩

theorem partition {α β : Type} {rel : α → β → Prop} {l r : List α} {ss : List β}
    (e : List.Forall₂ rel (l++r) ss) :
    ∃ a b, ss = a++b ∧ List.Forall₂ rel l a ∧ List.Forall₂ rel r b := by
  induction l generalizing ss with
  | nil => exact ⟨[],ss,rfl,.nil,e⟩
  | cons c l ih =>
    rw [List.cons_append] at e
    cases e with
    | cons h t =>
      obtain ⟨a,b,rfl,x,y⟩ := ih t
      exact ⟨_::a,b,rfl,.cons h x,y⟩

def spans (origins : List ℝ) (g : ColumnBand) :=
  intervals g.1 ((origins.filter fun x => decide (g.1 < x ∧ x < g.2)) ++ [g.2])

theorem selected (cs : List (PointCertificate S T G)) (g : ColumnBand) :
    spans (cs.map (fun c => c.origin.1)) g =
      intervals g.1 ((cs.filter (certIn g)).map (fun c => c.origin.1) ++ [g.2]) := by
  rw [spans,List.filter_map];rfl

end Archive
end DCH.Unified.Merger.DisjointCoreCreate
