module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Interval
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


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {name : Name}
  {side flip : Bool} {pt : Point} {xs : List Point} {old f : Heap} {src out : Start.Memory}
  {job : Work root I J K G name side flip pt xs old f src out}
open Launch (edited oldInner)

open Set
variable {u w lo hi : Loc} {g : Heap} {l d : BoundRec} {vs : List Loc}
  {handle : Word} {phi n : ℕ} {ys : List SiteData} {o : Forward.Memory}


variable {G' : Finset Shortcut} {bands : List (SiteBand T S G')}
  {α β : ℝ} {m₀ : HeldSegment T H tab}


theorem coface (op : Opposite (K:=H) tab bands) (entry : m₀ ∈ op.blocks) :
    ∃ c d : EdgeEquality T S G', SiteBand.reversed (.equality c) (.equality d) ∈ bands ∧
      m₀.a.point = c.point ∧ m₀.b.point = d.point := by
  induction op with
  | done => cases entry
  | forward p q tail ih =>
    obtain ⟨c,d,m,eq⟩ := ih entry
    exact ⟨c,d,List.mem_cons_of_mem _ m,eq⟩
  | reverse e f a b l r cells tail ih =>
    rw [Opposite.blocks,List.mem_cons] at entry
    rcases entry with rfl|m
    · exact ⟨e,f,List.mem_cons_self,l,r⟩
    obtain ⟨c,d,md,eq⟩ := ih m
    exact ⟨c,d,List.mem_cons_of_mem _ md,eq⟩

structure Domain (S T : Finset Point) (H : Finset Shortcut) (l r : ℝ) : Prop where
  span : ∀ t ∈ Icc l r, InnerSpan (UpperChain S) t ∧ InnerSpan (UpperChain T) t
  model : RoofSite S T (discretize T H) H l r
  above : ∀ t ∈ Ioo l r, roof (UpperChain S) t < roof (UpperChain (discretize T H)) t

theorem domain (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (back : ∀ k ∈ G', k.Local (upperClosure T) (upperClosure S))
    (op : Opposite (K:=H) tab bands) (entry : m₀ ∈ op.blocks)
    (tile : SiteBand.Tiling (discretize S G') α β bands) :
    Domain S T H m₀.a.point.1 m₀.b.point.1 := by
  obtain ⟨c,d,mem,l,r⟩ := coface op entry
  have spans (t : ℝ) (m : t ∈ Icc m₀.a.point.1 m₀.b.point.1) :
      InnerSpan (UpperChain S) t ∧ InnerSpan (UpperChain T) t :=
    ⟨m₀.a.span_pair m₀.b m,c.span_pair d (by rwa [←l,←r])⟩
  have normal := RoofSite.on_domains gp dis cuts spans
  rw [Finset.union_comm] at gp
  have prev := RoofSite.on_domains gp dis.symm back (fun t m => (spans t m).symm)
  refine ⟨spans,normal,?_⟩
  intro t m
  have pos : t ∈ Icc m₀.a.point.1 m₀.b.point.1 := ⟨m.1.le,m.2.le⟩
  apply reverse_polarity prev normal back cuts (spans t pos).2 pos
  apply (tile.restrictions _ mem).1.2.2
  rw [l,r] at m
  exact m

theorem Domain.interval (zone : Domain S T H α β) (before : α ≤ p.point.1) (after : q.point.1 ≤ β)
    (ord : p.Ordered q) (sub : vs.Sublist (x.lane sd))
    (items : vs.map (Loc.eval τ) = closedPart (UpperChain S) p.point.1 q.point.1) :
    Interval x sd τ vs p q :=
  ⟨ord,sub,items,fun _ m => (zone.span _ ⟨before.trans m.1,m.2.trans after⟩).1,
    zone.model.restrict before after,fun _ m =>
      zone.above _ ⟨before.trans_lt m.1,m.2.trans_le after⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
