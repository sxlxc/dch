module

public import DCH.Unified.Merger.GuardWindow.Certified
public import DCH.Merger.InitialCertificate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical


namespace Queue
open Set Overlay
variable {I J : Inputs} {U : Finset Point} {H : Finset Shortcut} {d : Bool}
    {l r : ℝ} {qs : List Ticket} {moved : Finset Point} {label : Ticket → Point}
local notation "S" => List.toFinset (Inputs.side J d)
local notation "T" => List.toFinset (Inputs.side J (!d))

/-- Adjacent bands can share an equality. One ticket per distinct changed
handle suffices. The expression below specifies the event labels. -/
def labels {A B : Finset Point} (I : Inputs) (moved : Finset Point)
    (bs : List (SiteBand A B H)) : Finset Point :=
  (((bs.flatMap SiteBand.handles).map EdgeEquality.point).toFinset).filter
    fun p => p ∉ I.equalities ∨ p ∈ moved

theorem from_tiling {bs : List (SiteBand S T H)} (tile : SiteBand.Tiling U l r bs)
    (model : RoofSite S T U H l r) (width : l < r)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (spans : ∀ x ∈ Icc l r, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (inside : ∀ x ∈ (J.equalities \ I.equalities) ∪ (moved : Set Point), x.1 ∈ Icc l r)
    (current : (moved : Set Point) ⊆ J.equalities)
    (a : Damage) (cross : RemoveBridges.Edge → Point) (damaged : moved ⊆ a.bridges.image cross)
    (scheduled : (qs.map label).toFinset = labels I moved bs) (nd : (qs.map label).Nodup) :
    Events I J qs label moved := by
  refine ⟨?_,nd,(Finset.card_le_card damaged).trans (Finset.card_image_le.trans a.small.1),current⟩
  rw [scheduled]
  ext z
  simp only [labels,Finset.mem_coe,Finset.mem_filter,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨e,_,rfl⟩,h|h⟩
    · left
      exact ⟨by rw [J.equalities_sides d]
                exact ⟨e.front,(front_unchanged cuts e.inner).mp e.facing⟩,h⟩
    exact .inr h
  intro m
  have actual : z ∈ J.equalities := m.elim And.left (fun p => current p)
  rw [J.equalities_sides d] at actual
  exact ⟨(tile.exact_equalities model width cuts gp dis spans (inside z m)).mpr actual,
    m.imp And.right id⟩

theorem Events.served {rs : List SearchResult} {h : Rows 10} {P : Ticket → Prop}
    (ev : Events I J qs label moved)
    (written : List.Forall₂ (fun q r => Sound q r ∧ h.lookup q.slot = some (contact q r) ∧ P q) qs rs)
    {z : Point} (mem : z ∈ (J.equalities \ I.equalities) ∪ (moved : Set Point)) :
    ∃ q r, (q,r) ∈ qs.zip rs ∧ label q = z ∧ h.lookup q.slot = some (contact q r) ∧
      P q ∧ r.departures.Nodup ∧ r.tests = r.departures.length+1 ∧
      ∀ᶠ t in levels, Update.Contact q.query r t := by
  rw [← ev.exactSet] at mem
  have occur := List.mem_toFinset.mp mem
  clear ev mem
  induction written with
  | nil => contradiction
  | @cons q r qs rs hit _ ih =>
    rw [List.zip_cons_cons]
    rcases List.mem_cons.mp occur with eq|tail
    · obtain ⟨⟨_,found⟩,row,a⟩ := hit
      exact ⟨q,r,List.mem_cons_self,eq.symm,row,a,found.once,found.tests,found.geometry⟩
    obtain ⟨a,b,m,good⟩ := ih tail
    exact ⟨a,b,.tail _ m,good⟩

end Queue

end DCH.Unified.Merger.GuardWindow
