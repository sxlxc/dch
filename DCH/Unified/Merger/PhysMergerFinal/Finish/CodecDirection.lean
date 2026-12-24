module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecBrackets
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPermutation
import Mathlib.Tactic

/-! Cut and crossing certification for the compressed edit, given geometric transport of the ordinary bands. -/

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


open SymbolicCreate
def Ordinary (x : Data) (τ : Params) (J : Inputs) (d : Bool) : Prop :=
  Certified τ (J.side d) (J.side (!d)) (x.family τ (!d)) (History.plain x d) ∧
    ArchiveSpacing τ (J.side d).toFinset (J.side (!d)).toFinset (x.family τ (!d))
      ((x.archive d).filter fun s => s.owner.isNone)

include w
theorem Repaired.contacts (d : Bool) :
    ∀ᶠ τ in levels, ∀ z ∈ x.archive d, ∀ o ∈ z.owner,
      atCrossing τ (painted τ J G) d (revise ll rr z) (reowner ll rr o) := by
  refine (eventually_all_finite (x.archive d).finite_toSet).mpr fun z m => ?_
  cases e : z.owner with
  | none => exact Eventually.of_forall fun _ _ p => (by cases p)
  | some o =>
    filter_upwards [w.crossing m e] with τ contact
    intro q eq
    cases Option.some.inj eq
    exact contact

theorem Repaired.direction (d : Bool) :
    ∀ᶠ τ in levels, Ordinary (Codec.candidate x y ll rr stream) τ (painted τ J G) d →
      Direction τ (painted τ J G) (Codec.candidate x y ll rr stream) d := by
  have prep := w.prepared
  have old := prep.inside.layout.logical
  filter_upwards [prep.model.exact,old.geometry,w.contacts d,
    prep.inside.runs prep.model d] with τ geometry before contacts runs
  intro ordinary
  let N := painted τ J G
  obtain ⟨f,lane,owners⟩ := geometry d
  have dir := before.2.1.directions d
  refine ⟨lane,f.valid,f.active,f.apart,owners,?_,?_,?_,?_,?_,ordinary.1,ordinary.2⟩
  · intro c mc
    obtain ⟨z,mz,_,left,right⟩ := prep.model.cuts _ _ mc
    rw [left,right]
    exact dir.cutPool z (retained_mem.mp mz).1
  · intro k mk
    have past := dir.strictLocal k ((f.exactFamily k).mp mk).1
    apply past.shrink (geometry (!d)).1.shrink f.shrink
    intro v mv
    rwa [←mem_upperChain,←before.1.legal.side_canonical,←List.mem_toFinset]
  · intro c mc
    obtain ⟨l,r,br,run⟩ := runs c mc
    exact ⟨l,r,br.left,br.right,br.neLeft,br.neRight,br.leftTip,br.rightTip,
      br.nonempty,run⟩
  · intro z mz
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mz
    exact dir.polarity v mv
  intro z mz o mo
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mz
  obtain ⟨u,mu,rfl⟩ := Option.map_eq_some_iff.mp mo
  exact contacts v mv u mu

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
