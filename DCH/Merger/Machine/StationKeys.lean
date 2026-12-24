module

public import DCH.Merger.Machine.StationJoin
public import DCH.Merger.Machine.LostEqualityPhasePorts
import Mathlib.Tactic

/-! A station record depends on its owner key. Replacing the facing shortcut family or retyping the unchanged sites preserves its seed and payload. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Historical GuardIndex Cslib.Algorithms.Lean
open scoped Classical


namespace Stations

variable {book out : StationStore} {i j k : ℕ}

open Overlay
variable {S T V : Finset Point} {G H : Finset Shortcut} {tab : CandidateTable S}
  {a b c : SiteEnd S T G} {site : Sites tab a b} {v : StationSeed}
  {x y : SiteKey} {ks : List SiteKey}

structure Names where
  owner : SiteKey → ℕ
  pub : Point → EndRow
  faces : Point → EndRow

def address (p : EndPort) : ℕ :=
  match p.face with
  | .ptr id => id
  | _ => p.guard

def Names.dataFor (n : Names) (x : SiteKey) : EndPort :=
  ⟨n.owner x,crossingWord n.pub x,match x with
    | .inl _ => .nil
    | .inr q => .ptr (n.faces q).addr⟩

def Names.id (n : Names) (x : SiteKey) := address (n.dataFor x)
def Names.atSite (n : Names) (a : SiteEnd S T G) := n.id (ownerKey a)
def Names.port (n : Names) := @endPort S T G n.owner n.pub n.faces

def Fits (S : Finset Point) (v : StationSeed) : SiteKey → Prop
  | .inl p => v.origin=p ∧ v.vertex=true ∧
      ∃h:v.index<(UpperChain S).length,p=(UpperChain S)[v.index]
  | .inr p => v.origin=p ∧ v.vertex=false ∧
      ∃h:v.index<(UpperChain S).length,(edgeAt (UpperChain S) v.index h).On p

theorem fits_iff : Fits S v (ownerKey a) ↔ v.Valid a := by cases a <;> rfl

def keys {a b : SiteEnd S T G} (w : Sites tab a b) := (a::w.records).map ownerKey

variable {n : Names}

theorem Names.data_eq (n : Names) (a : SiteEnd S T G) :
    n.dataFor (ownerKey a)=n.port a := by cases a <;> rfl

def Loaded (S : Finset Point) (book : StationStore) (n : Names) (x : SiteKey) :=
  ∃z,book (n.id x)=some z ∧ Fits S z.seed x ∧ z.port=n.dataFor x

theorem loaded_iff : Loaded S book n (ownerKey a) ↔
    ∃z : StationNode,z.Held book n.atSite n.port a := by
  simp only [Loaded,fits_iff,Names.data_eq]
  exact ⟨fun ⟨z,h,a,b⟩ => ⟨z,h,a,b⟩,fun ⟨z,h⟩ => ⟨z,h.read_,h.seed,h.port_⟩⟩

structure Line (S : Finset Point) (book : StationStore) (n : Names) (ks : List SiteKey) : Prop where
  rows : ∀k∈ks,Loaded S book n k
  walk : (ks.map n.id).IsChain (linked book)

theorem links_iff {u w : StationNode} (hu : book i=some u) (hw : book j=some w) :
    linked book i j ↔ u.next=j ∧ w.prev=i := by simp [linked,following,previous,hu,hw]

theorem station_iff (s : Sites tab a b) :
    StationLine book n.atSite n.port s ↔ Line S book n (keys s) := by
  induction s with
  | done a =>
    constructor
    · intro h
      refine ⟨?_,by simp [keys,Sites.records]⟩
      intro k m
      obtain rfl : k=ownerKey a := by simpa [keys,Sites.records] using m
      exact loaded_iff.mpr h.first
    · intro h
      obtain ⟨z,data⟩ := loaded_iff.mp (h.rows _ List.mem_cons_self)
      exact .point _ z data
  | @step a b c cell tail ih =>
    constructor
    · intro h
      cases h with
      | step _ u w left right next prev rest =>
        have tl := ih.mp rest
        refine ⟨?_,List.isChain_cons_cons.mpr ⟨(links_iff left.read_ right.read_).mpr ⟨next,prev⟩,tl.walk⟩⟩
        intro k m
        rcases List.mem_cons.mp m with rfl|m
        · exact loaded_iff.mpr ⟨_,left⟩
        exact tl.rows k m
    · intro h
      obtain ⟨u,l⟩ := loaded_iff.mp (h.rows _ List.mem_cons_self)
      have rest := ih.mpr ⟨fun k m => h.rows k (List.mem_cons_of_mem _ m),h.walk.tail⟩
      obtain ⟨w,r⟩ := rest.first
      obtain ⟨next,prev⟩ := (links_iff l.read_ r.read_).mp (List.isChain_cons_cons.mp h.walk).1
      exact .step cell u w l r next prev rest

end Stations

end DCH.Merger.Physical.PaperReplace
