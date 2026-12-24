module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Evidence
public import DCH.Merger.ReestablishCertificatePair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open PerturbCmp Overlay
namespace Archive
variable {S T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
   {τ : Params} {xs : List SiteData} {pieces : List (HeldSegment T G tab)}

def Records (τ : Params) (pieces : List (HeldSegment T G tab)) (xs : List SiteData) :=
  List.Forall₂ (Written τ) (pieces.flatMap fun block => ends block.cells) xs

theorem split_rows {α : Type} {r : α → SiteData → Prop} {a b : List α}
    (h : List.Forall₂ r (a ++ b) xs) :
    ∃ l m, xs = l ++ m ∧ List.Forall₂ r a l ∧ List.Forall₂ r b m := by
  induction a generalizing xs with
  | nil => exact ⟨[],xs,rfl,.nil,h⟩
  | cons x a ih =>
    rw [List.cons_append] at h
    cases h with
    | cons head tail =>
      obtain ⟨l,m,rfl,one,two⟩ := ih tail
      exact ⟨_::l,m,rfl,.cons head one,two⟩

theorem groups (rows : Records τ pieces xs)
    (models : ∀ z ∈ pieces, RoofSite S T (discretize T G) G z.a.point.1 z.b.point.1) :
    ∃ groups : List (List SiteData), groups.flatten = xs ∧
      pieces.Forall₂ (fun z block => aligned τ z.cells block ∧
        SiteBand.Tiling (discretize T G) z.a.point.1 z.b.point.1 (cellBands z.cells)) groups := by
  induction pieces generalizing xs with
  | nil => cases rows;exact ⟨[],rfl,.nil⟩
  | cons z zs ih =>
    rw [Records,List.flatMap_cons] at rows
    obtain ⟨l,m,rfl,left,right⟩ := split_rows rows
    obtain ⟨gs,eq,h⟩ := ih right (fun a n => models a (.tail _ n))
    exact ⟨l::gs,by rw [List.flatten_cons,eq],.cons
      ⟨alignment z.cells left,tiling z.cells (models _ List.mem_cons_self)⟩ h⟩

/-- The physical list is in emission order, with one entry per cell.
Both payload and joined cells use the closed interval of the source lane. -/
structure Publication (τ : Params) (A B : List Point) (G : Finset Shortcut)
    (xs : List SiteData) : Prop where
  layout : ∃ (chain : A = UpperChain A.toFinset)
    (pieces : List (HeldSegment B.toFinset G (storedRows A chain))),
    pieces.map Seeding.columns = realBands A B ∧ Records τ pieces xs ∧
    ∀ z ∈ pieces, RoofSite A.toFinset B.toFinset (discretize B.toFinset G) G z.a.point.1 z.b.point.1

theorem Publication.certified {A B : List Point} (h : Publication τ A B G xs) :
    Certified τ A B G xs := by
  obtain ⟨chain,ps,cols,rows,models⟩ := h.layout
  obtain ⟨gs,flat,align⟩ := groups rows models
  exact ⟨chain,ps,gs,cols,flat,align⟩

end Archive

end DCH.Unified.Merger.DisjointCoreTwoPhase
