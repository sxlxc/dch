module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecOwners
import Mathlib.Tactic

/-! Each repaired owner denotes a canonical mixed edge of the new upper hull. Undamaged contacts retain their supporting edge. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


theorem same_edge {a u r s : Point} (first : Adjacent (upperVertices S) a u)
    (second : Adjacent (upperVertices S) r s) (at_end : a = r ∨ u = s) :
    (a,u) = (r,s) := by
  by_contra ne
  rcases edges_ordered upperVertex_x_injective first second ne with le|le
  · rcases at_end with rfl|rfl
    · exact first.2.2.1.not_ge le
    exact second.2.2.1.not_ge le
  rcases at_end with rfl|rfl
  · exact second.2.2.1.not_ge le
  exact first.2.2.1.not_ge le

structure Preserved (o : OwnerRec) (τ : Params) (A B : Inputs) : Prop where
  left : ∀ a u : Point, a = o.leftSrc.eval τ →
    Adjacent (upperVertices (A.side o.left.side).toFinset) a u →
    Adjacent (upperVertices (B.side o.left.side).toFinset) a u
  right : ∀ v b : Point, b = o.rightSrc.eval τ →
    Adjacent (upperVertices (A.side (!o.left.side)).toFinset) v b →
    Adjacent (upperVertices (B.side (!o.left.side)).toFinset) v b

theorem preserved (old : Quartet x o l r) (now : Quartet y o l r)
    (before : ∀ d, (x.lane d).map (Loc.eval τ) = UpperChain (A.side d).toFinset)
    (after : ∀ d, DisjointCoreFront.ChainAt (y.lane d) τ (B.side d).toFinset) :
    Preserved o τ A B := by
  constructor
  · rintro a u rfl edge
    have eq := same_edge edge (old.left.eval (before _)) (.inl rfl)
    rw [(Prod.mk.inj eq).2]
    exact now.left.eval (after _).order
  rintro v b rfl edge
  have eq := same_edge edge (old.right.eval (before _)) (.inr rfl)
  rw [(Prod.mk.inj eq).1]
  exact now.right.eval (after _).order

theorem Preserved.canonical (fixed : Preserved o τ A B)
    (can : o.canonical τ A) (small : ∃ u v, Rim.Nested A.left.toFinset A.right.toFinset u v) :
    o.canonical τ B := by
  obtain ⟨opp,ev⟩ := can
  obtain ⟨u,v,n⟩ := small
  rw [opp] at ev
  have proper : DisjointCoreCreate.Bridge.Proper (A.side o.left.side).toFinset
      (A.side (!o.left.side)).toFinset (o.left.eval τ) (o.right.eval τ)
      (o.leftSrc.eval τ) (o.rightSrc.eval τ) := by
    cases side : o.left.side
    · rw [side] at ev;exact DisjointCoreCreate.Bridge.west n ev
    rw [side] at ev;exact DisjointCoreCreate.Bridge.east n ev
  obtain ⟨a,b,q,left,right,west,east,xl,xr,rises,span⟩ := proper
  refine ⟨opp,?_⟩
  rw [opp]
  exact .transverse _ _ q (fixed.left _ _ rfl left) (fixed.right _ _ rfl right)
    west east xl xr rises span

theorem old_contacts (g : Graph x root h) (m : o ∈ DisjointCoreFront.owners x) :
    o.left ∈ x.lane o.left.side ∧ o.right ∈ x.lane o.right.side := by
  obtain ⟨s,n,owner⟩ := List.mem_filterMap.mp m
  obtain ⟨b,mz⟩ : ∃ b, s ∈ x.archive b := by
    rcases List.mem_append.mp n with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mz
  obtain ⟨_,l,a,_⟩ := ((g.resident b).rows i hi).2.2.2.2 o owner
  have old (v : Loc) (mem : v ∈ x.all) : v ∈ x.lane v.side := by
    obtain ⟨_,_,hit,_⟩ := locate_node g mem
    exact List.mem_of_getElem? hit
  exact ⟨old _ l,old _ a⟩

def OnHull (o : OwnerRec) (τ : Params) (A : Inputs) :=
  o.canonical τ A ∧ (o.edge τ) ∈ (initialBridges A.left A.right).1

include w
theorem Repaired.preserved (m : o ∈ DisjointCoreFront.owners x) :
    ∀ᶠ τ in levels, Preserved o τ (painted τ I K) (painted τ J G) := by
  have prep := w.prepared
  obtain ⟨l,r,old⟩ := pick_quartet prep.inside.layout m
  have now := prep.inside.quartet prep.model m old
  filter_upwards [prep.inside.layout.logical.geometry,prep.guard.2.2] with τ past current
  exact Codec.preserved old now
    (fun d => (past.2.1.directions d).source.trans (past.1.legal.side_canonical d)) current.1

theorem Repaired.edge (m : o ∈ DisjointCoreFront.owners x) :
    ∀ᶠ τ in levels, OnHull (reowner ll rr o) τ (painted τ J G) := by
  rcases w.owners m with ⟨l,r,eq⟩|⟨_,_,_,_,_,_,_,hit,eq⟩
  · rw [eq]
    have prep := w.prepared
    have lay := prep.inside.layout
    obtain ⟨_,_,_,live,_⟩ := lay.physical
    obtain ⟨left,right⟩ := old_contacts live.graph m
    obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp m
    filter_upwards [w.preserved m,lay.logical.geometry,prep.guard.2.2,
      Seek.nested lay.logical.legal K,prep.inside.call.geometry,
      TieBookWrapper.padded prep.inside.call.pivot.2.2.2 G] with τ keep past now small step pad
    obtain ⟨prior,cert,_⟩ := past
    have can := keep.canonical (cert.sources z mz o own) small
    have shrinks := step.1.edit.union_shrinks
    rw [step.1.result] at shrinks
    have use (d) (v : Loc) (mv : v ∈ x.lane d) (off : v ≠ a.pivot) :
        v.eval τ ∈ ((painted τ J G).side d).toFinset := by
      rw [← (now.1 d).full,List.mem_toFinset]
      exact List.mem_map_of_mem (retain prep.model mv off)
    have hl := use _ _ left l
    have hr := use _ _ right r
    have adj := adjacent_persists (owner_span live.graph cert.bare prior.legal m).1 shrinks
      (Tie.side_in (List.mem_toFinset.mp hl)) (Tie.side_in (List.mem_toFinset.mp hr))
    rw [can.1] at hr
    exact ⟨can,Start.Ticket.mixed pad (by rw [Start.Ticket.sides];exact adj) hl hr⟩
  rw [eq]
  exact hit.geometry.mono fun _ ok => ok.2

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
